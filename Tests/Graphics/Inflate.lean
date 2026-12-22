import LeanGtk.Graphics.Inflate
import Tests.Kit.Suite
import Tests.Kit.Gen
import Tests.Kit.Prop

/-!
# Inflate tests (task 2.12a)

* Known answers from Python's `zlib` (safe-pdf's vectors): `"hello"` and the empty input at
  levels 0, 1, 6, 9 and as raw DEFLATE; hand-built fixed blocks with an overlapping copy.
* Dynamic-Huffman streams generated with CPython's `zlib` (scratch script, not in the repo)
  over data that `textOf`/`rndOf` below regenerate exactly (the same LCG): levels 9 and 1, raw
  DEFLATE, a stream with full flushes (fixed or dynamic blocks separated by empty stored
  blocks, and an incompressible middle part) and a 256 KiB zero bomb.
* Malformed input gives an error value: every truncation of a stream, bad zlib headers,
  `FDICT`, a wrong Adler-32, block type 3, bad stored lengths, a distance before the start,
  random byte corruption; an output over the limit gives `Error.limitExceeded kind …`.
* Round trips on random data: `zlibStored`, `deflateStored`, the fast fixed encoder
  (`Deflate.deflateFixed`, `zlibFixed`) and safe-pdf's reference `Deflate.Ref.deflateFixed`,
  with and without LZ77; the counted twin agrees with the decoder and stays within its bound.
-/

namespace Tests.Graphics.Inflate

open LeanGtk Tests.Kit

/-! ## Helpers -/

/-- Hex string to bytes; non-hex characters are skipped. -/
def ofHex (s : String) : ByteArray :=
  let ns := s.toList.filterMap fun c =>
    if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
    else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87) else none
  go ns ByteArray.empty
where
  /-- Pair up nibbles. -/
  go : List Nat → ByteArray → ByteArray
    | a :: b :: r, acc => go r (acc.push (a * 16 + b).toUInt8)
    | _, acc => acc

/-- One step of the LCG shared with the generator script. -/
def lcg (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

/-- The words of `textOf`. -/
def words : Array String :=
  #["the", "quick", "brown", "fox", "jumps", "over", "lazy", "dog", "lean", "gtk", "inflate",
    "huffman"]

/-- `n` bytes of space-separated words chosen by the LCG from `seed` (as the script). -/
def textOf (n seed : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (n + 16)
  let mut x := seed
  while b.size < n do
    x := lcg x
    b := b ++ (words[(x / 65536) % 12]?.getD "").toUTF8 |>.push 32
  return b.extract 0 n

/-- `n` LCG bytes from `seed` (as the script). -/
def rndOf (n seed : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  let mut x := seed
  for _ in [0:n] do
    x := lcg x
    b := b.push ((x / 65536) % 256).toUInt8
  return b

/-- `n` pseudo-random bytes from `seed` over the first `k` byte values (`k = 0`: runs of a
random byte, `k = 1`: zeros). -/
def bytesOf (n k seed : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity n
  let mut x := seed % 2147483648
  let mut run := 0
  let mut v : UInt8 := 0
  for _ in [0:n] do
    x := lcg x
    if k = 0 then
      if run = 0 then
        v := ((x / 65536) % 256).toUInt8
        run := (x / 256) % 300 + 1
      run := run - 1
      b := b.push v
    else
      b := b.push ((x / 65536) % k).toUInt8
  return b

/-- `b` with byte `i` xor-ed with `mask` (unchanged when `i` is out of range). -/
def flipAt (b : ByteArray) (i : Nat) (mask : UInt8) : ByteArray :=
  if h : i < b.size then b.set i (b[i] ^^^ mask) h else b

/-- A generous limit. -/
def big : Nat := 1 <<< 24

/-- The limit kind the tests name. -/
def kind : LimitKind := .imageSide

/-- Success with exactly these bytes. -/
def okEq (r : Result ByteArray) (expected : ByteArray) : Bool :=
  match r with
  | .ok o => o.data == expected.data
  | .error _ => false

/-- Failure with `Error.malformed` from `src`. -/
def isMalformed (src : String) (r : Result ByteArray) : Bool :=
  match r with
  | .error (.malformed s _ _) => s == src
  | _ => false

/-- Failure with `Error.malformed` whose message is `msg`. -/
def isMalformedMsg (msg : String) (r : Result ByteArray) : Bool :=
  match r with
  | .error (.malformed _ _ m) => m == msg
  | _ => false

/-- Failure with the limit error for `kind` and `limit`, the value exceeding it. -/
def isLimit (limit : Nat) (r : Result ByteArray) : Bool :=
  match r with
  | .error (.limitExceeded k v b) => k == kind && b == limit && v > limit
  | _ => false

/-- Any failure. -/
def isError (r : Result ByteArray) : Bool :=
  match r with
  | .error _ => true
  | .ok _ => false

/-- A zlib decode with the default limit kind. -/
def zd (limit : Nat) (b : ByteArray) : Result ByteArray := Inflate.zlibDecode kind limit b

/-- A raw inflate with the default limit kind. -/
def rd (limit : Nat) (b : ByteArray) : Result ByteArray := Inflate.inflate kind limit b

/-! ## Vectors (CPython `zlib`) -/

/-- Python `zlib.compress(text 3000 1, 9)`: 607 bytes, output 3000 bytes, Adler-32 3961868760. -/
def textL9 : ByteArray := ofHex <|
  "78da75565b42c34008bc4aae56356dd5daf8687d9d5e016166d8f523d984b00c8f81cdcdebf6715eeecffbd3eeb2"
  ++ "2e87cbe372b71dfc3a5ef7fba7dd7939edbebf96fdf6b95c8e6bbcbc5cef6f1febbb89eddaded7d7129a21db63ab"
  ++ "efb9119c543315bb0ac38da4d6693578bbb9786e22d794877386ebfe9689f4c8420b4b26c9dd217137dc65dbf170"
  ++ "7d7a7ed3349467f66296dcb180ccbcd925ca993bd79500fb1a5e98ae008523811277178b6721b7ada19d9e40eec8"
  ++ "c86666084a81eee5302d42aa125539356f93f298d942657ae573b8a96f95fab0853285ef99f449e01c81d047230f"
  ++ "981662d591dd13ff4bc3763277c3807fe22295cbda29d910bdeca0a4b81e163dc849dba16e13b2365a672298f1b9"
  ++ "928da1e3e3db48bfea54d7a4f08b287da018baf401b1ab777438fd17fd4aad9ded2bc29153fe39c1b862146ac7cc"
  ++ "f79a198dfdb3cce5e0cb2e4a48e9ddcae93ae47c3a0a2278d9d572ae9a947cf3c1fc843eb8431d2ab663277d2d9a"
  ++ "17f1898632e20b00538be28ac7a172e031a60da153015be85c144e253c4c0c369fd4abe1559d49792bbe80f23a26"
  ++ "134b7b0c4d50caa1007798a34525f8d8c9d7d78a9b4ac0d175a2fa0d03af2a56a59c8c11e9f95ec9c025b03e145c"
  ++ "58d3b1cd3058a4532c8f9d2cc690a231c993d6e1ea678d317ab54380ab63422da22a1c34d2a7b8389980da33cabf"
  ++ "4243cfc0b0f4d42801b92c461408e7f23a4e6c3e3eff3f1f79669525fd8dcadc22d29abf6c9d792f4718f64d7fa3"
  ++ "f073d2e8c7c706024c694b5e311363502b2c7fa83a2167c731176e8caf376d7f2f4f39cd3a41949fadcbc7e9912b"
  ++ "bafaf7f603ec2551d8"

/-- Python `zlib.compress(text 3000 1, 1)`: 702 bytes, output 3000 bytes, Adler-32 3961868760. -/
def textL1 : ByteArray := ofHex <|
  "78016d945b5623410c43b7d25b0b4c0221216120611eab9f73a596cbd5938fae872d4bb22bf0f479fd75598e97c3"
  ++ "7977db2f2fb7d3f2e3faa2eff57e38bcef2ecb79f7f7cf72b8fe5e6eaf7b5f7ede8fcfa72579c27cd7effd670521"
  ++ "a2865d044f934e6a81f0958648e2e6bc479e45e1c714a14a91cda12bbf451147b4672622a97644366499b2b7fbfb"
  ++ "c75721948b882e30c998253337f6099cd9093b3518baec7681ef4444642356f1aa70bcebe238a546c7cd884b794c"
  ++ "3313026890d5f51cb4df94ea89341b7e0fd1768da87d8c7168eb579120e539dbe67cabd19bcb2b417b4718de88b7"
  ++ "c67b07e154afe541378b6e5a845202dddee4bf1054469db36555dc1fa92c3bdf2bba468c423f4faf995593add390"
  ++ "51b43ed1ff3fd680cc5a83403ca9ec8d2321a98df67a6746931b4fd2da27a1eab486624649b29e6395e549838dbc"
  ++ "4d5b55d6038000b229d807da6a22c61ee2d66a2893ca1d7fa26ffea0783439b0f9b015c97069101110692e26d7dc"
  ++ "02ceeee6036c56609f2a8c6cc3c7033ecd0e5e0eb408f680db136b591d4b0bca75a8bc9492f15602a66512ad2f1f"
  ++ "d31558bd1c2c4eb9aa947c6d0fb869bd5da7510e87d1e8f464f5a4e8321b3e75a1a5c951cde76a4908d21fdef0de"
  ++ "bf20036c8057c8d23e247a86d9639802dbeea045befadc0e4fb9d5303949d0ae6d11d249cb66fcd1ceaedaed4b5a"
  ++ "d751898d09ad96f8d703b3240c4c178d514757300a2cb2f3055d23322cb66a0409b8dddc90ce1b3bd339fb6faac7"
  ++ "6709d7c1e293b3ae1de39b759d8573a8c6d376079598da99df4512c90fbd44c68f8ba959b77ed1351d0d783c8e61"
  ++ "5e6dd0ab2319392d53035d3125e982cc76744a449e3abb47e63504028dbaea87ee83b148b5634aaed4455b446a30"
  ++ "d131259d04a0011ba0cea768c2c827f4b04409b7b8c99eb281ecfd25bb45e75e4e13c04f8ae611b9df1a7d572118"
  ++ "82ec6e76fd43ff07ec2551d8"

/-- Python `raw DEFLATE (wbits -15, level 6) of text 3000 1`: 601 bytes, output 3000 bytes, Adler-32 3961868760. -/
def textRaw : ByteArray := ofHex <|
  "75565b42c34008bc4aae56356dd5daf8687d9d5e016166d8f523d984b00c8f81cdcdebf6715eeecffbd3eeb22e87"
  ++ "cbe372b71dfc3a5ef7fba7dd7939edbebf96fdf6b95c8e6bbcbc5cef6f1febbb89eddaded7d7129a21db63abefb9"
  ++ "119c543315bb0ac38da4d6693578bbb9786e22d794877386ebfe9689f4c8420b4b26c9dd217137dc65dbf1707d7a"
  ++ "7ed3349467f66296dcb180ccbcd925ca993bd79500fb1a5e98ae008523811277178b6721b7ada19d9e40eec8c866"
  ++ "66084a81eee5302d42aa125539356f93f298d942657ae573b8a96f95fab0853285ef99f449e01c81d047230f9816"
  ++ "62d591dd13ff4bc3763277c3807fe22295cbda29d910bdeca0a4b81e163dc849dba16e13b2365a672298f1b9928d"
  ++ "a1e3e3db48bfea54d7a4f08b287da018baf401b1ab777438fd17fd4aad9ded2bc29153fe39c1b862146ac7ccf79a"
  ++ "198dfdb3cce5e0cb2e4a48e9ddcae93ae47c3a0a2278d9d572ae9a947cf3c1fc843eb8431d2ab663277d2d9a17f1"
  ++ "898632e20b00538be28ac7a172e031a60da153015be85c144e253c4c0c369fd4abe1559d49792bbe80f23a26134b"
  ++ "7b0c4d50caa1007798a34525f8d8c9d7d78a9b4ac0d175a2fa0d03af2a56a59c8c11e9f95ec9c025b03e145c58d3"
  ++ "b1cd3058a4532c8f9d2cc690a231c993d6e1ea678d317ab54380ab63422da22a1c34d2a7b8389980da33cabf4243"
  ++ "cfc0b0f4d42801b92c461408e7f23a4e6c3e3eff3f1f79669525fd8dcadc22d29abf6c9d792f4718f64d7fa3f073"
  ++ "d2e8c7c706024c694b5e311363502b2c7fa83a2167c731176e8caf376d7f2f4f39cd3a41949fadcbc7e9912bbafa"
  ++ "f7f603"

/-- Python `text 1200 3 [0,600) ++ rnd 400 2 ++ text 1200 3 [600,1200) with Z_FULL_FLUSH between parts, level 9`: 796 bytes, output 1600 bytes, Adler-32 1306689808. -/
def multi : ByteArray := ofHex <|
  "78da64515b12c2200cbc0a574385524b8b56f0757add0442987eb4b379ec661342f17eb59bf1e96da6bc98e8fe41"
  ++ "b4df8fb996f5f6a01c6a94bfa4c9a4a7dbcdbcf968b3a32abe7b99cf4b65b082ab9a9c0b754a0e4ed529c2280096"
  ++ "8018a246407cdad36b9391106d5877354cca6452d6a188f5156c9bf53d19a9c6a379cec81dd81a27876db8d011e4"
  ++ "89012add139d6d8fae3ceeaadc7281580ad24fdc401752c313e919620f147922ddc1c3f4ad8f77ed6e5b9fd8e034"
  ++ "683f000000ffff0090016ffe8c21ff72edd718d94e139513dc1b63fc9306f6bf9ce506e06db00a059ff275878e34"
  ++ "b3bcb32be202c0a1518c8023b9ec6d6f3d640e9c23ec170750033f018536df3a5c714fec000900c7af8559a0f130"
  ++ "53d8955fd38d7082ca83d5ed0fd1d364f74b3168bab32b44859ee9d65e28c31ebc573788e250a6f9ff3cd19c07f7"
  ++ "17694f7f6c7aeb17190dc73e36588853e710200559b8337c7baa2d497de6200e099e5eed447ddab183bb3fbfcde2"
  ++ "cebb155df8f934c5bfaaa8ebcdc30fa551ac61599daef04b811921a66538e84c28f6055dbc4c00897d72e51656c1"
  ++ "c0b0926ad7f483d9aabbd5e7ab26afc2bd6e8f9c6e69e216f5db666bea82405dc7dfdde023c68987a8a5d0b2d994"
  ++ "98758620fa470ad7e56f4b93712e6f8704ad5e0b27a5fc2726d023e1691363479568793b628d90013a6e39899753"
  ++ "2c7d1ac9bc0b6a521c6fd2cc544799a1019620b4cf95be07b73e5c2cf996cf71d9bdf8cb19b69d7e39f7069271b0"
  ++ "57f66adcb171c008074c39e6c0c1c29111222d9e19c9ade6b9c30d16393bb3f39ca8586ebfb6846b34f5cc510000"
  ++ "00ffff6d916b1283201083afc2d56c0bbea5b5dad7e9db2413c599fe10d96cf6db05ba75bcde437ec4395c721d86"
  ++ "584d8a3a26eaa50fed94866a89e1b6b6e79e0a9c8ab4366b4ae3af30e557589a280a4c3043c4472a17db69dbfca7"
  ++ "393f853842dd1e99a1fabc0f824d68463670e567b3ffea02bb95728f8abf87b1c81e9a8fdb23d6118ecd341808c0"
  ++ "d9c623d0568305405a3bad3caf2fd22514cbb311a8f782acf1502588629b8bc7c5747c740025ed6310cacc3eb8a7"
  ++ "41207f7959c518edf4054de28110"

/-- Python `zlib.compress(bytes(2^18), 9)`: 277 bytes, output 262144 bytes, Adler-32 3932161. -/
def bomb : ByteArray := ofHex <|
  "78daedc13101000000c2a0f54fed6d07a00000000000000000000000000000000000000000000000000000000000"
  ++ "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
  ++ "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
  ++ "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
  ++ "00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
  ++ "0000000000000000000000000000000000000000000000000000000000000000000000000000000000de00003c00"
  ++ "01"

/-! ## Checks -/

/-- Known answers (safe-pdf's Python vectors) and hand-built blocks. -/
def knownAnswers : IO Nat := do
  let mut fails := 0
  let hello := "hello".toUTF8
  for (label, hex) in [("empty, level 0", "7801010000ffff00000001"),
      ("empty, level 1", "7801030000000001"), ("empty, level 6", "789c030000000001"),
      ("empty, level 9", "78da030000000001")] do
    fails := fails + (← expect s!"zlib {label}" (okEq (zd big (ofHex hex)) ByteArray.empty))
  for (label, hex) in [("level 0 (stored)", "7801010500faff68656c6c6f062c0215"),
      ("level 1", "7801cb48cdc9c90700062c0215"), ("level 6", "789ccb48cdc9c90700062c0215"),
      ("level 9", "78dacb48cdc9c90700062c0215")] do
    fails := fails + (← expect s!"zlib \"hello\" {label}" (okEq (zd big (ofHex hex)) hello))
  fails := fails + (← expect "raw \"hello\"" (okEq (rd big (ofHex "cb48cdc9c90700")) hello))
  fails := fails + (← expect "fixed block with a back-reference: \"aaaa\""
    (okEq (rd big (ofHex "4b040200")) "aaaa".toUTF8))
  fails := fails + (← expect "fixed block with an overlapping copy of length 258"
    (okEq (rd big (ofHex "4b4c1a8500")) (ByteArray.mk
      ((List.range 260).map (fun i => if i % 2 == 0 then (97 : UInt8) else 98)).toArray)))
  return fails

/-- Dynamic-Huffman and multi-block streams from Python. -/
def dynamicStreams : IO Nat := do
  let mut fails := 0
  let t := textOf 3000 1
  fails := fails + (← expect "the LCG text matches the script's Adler-32"
    (Checksum.adler32 t == 3961868760))
  fails := fails + (← expect "dynamic Huffman, level 9" (okEq (zd big textL9) t))
  fails := fails + (← expect "dynamic Huffman, level 1" (okEq (zd big textL1) t))
  fails := fails + (← expect "dynamic Huffman, raw DEFLATE" (okEq (rd big textRaw) t))
  let t2 := textOf 1200 3
  let m := t2.extract 0 600 ++ rndOf 400 2 ++ t2.extract 600 1200
  fails := fails + (← expect "multi-block stream with full flushes" (okEq (zd big multi) m))
  fails := fails + (← expect "256 KiB zero bomb under a large limit"
    (match zd big bomb with
     | .ok o => o.size == 262144 && o.data.all (· == 0)
     | .error _ => false))
  fails := fails + (← expect "the exact limit is accepted" (okEq (zd 3000 textL9) t))
  return fails

/-- A fixed block whose first symbol is a match (nothing to copy from). -/
def distTooFar : ByteArray :=
  ((Deflate.Ref.BitWriter.empty.put 3 3).putMatch 3 1 |>.putLit 256).finish

/-- Malformed or over-limit inputs give error values. -/
def malformed : IO Nat := do
  let mut fails := 0
  fails := fails + (← expect "every truncation of a dynamic stream is malformed"
    ((List.range textL9.size).all fun n => isMalformed "zlib" (zd big (textL9.extract 0 n)) ||
      isMalformed "inflate" (zd big (textL9.extract 0 n))))
  fails := fails + (← expect "every truncation of a raw stream is malformed"
    ((List.range textRaw.size).all fun n => isMalformed "inflate" (rd big (textRaw.extract 0 n))))
  fails := fails + (← expect "a truncated trailer is reported"
    (isMalformedMsg "missing Adler-32 trailer" (zd big (textL9.extract 0 (textL9.size - 1)))))
  fails := fails + (← expect "empty input: truncated header"
    (isMalformedMsg "truncated header" (zd big ByteArray.empty)))
  fails := fails + (← expect "CM = 9 is rejected"
    (isMalformedMsg "unknown compression method" (zd big (ofHex "7901030000000001"))))
  fails := fails + (← expect "CINFO = 8 is rejected"
    (isMalformedMsg "invalid window size" (zd big (ofHex "8801030000000001"))))
  fails := fails + (← expect "a bad FCHECK is rejected"
    (isMalformedMsg "incorrect header check" (zd big (ofHex "7800030000000001"))))
  fails := fails + (← expect "FDICT is unsupported"
    (match zd big (ofHex "78bb030000000001") with
     | .error (.unsupported _) => true
     | _ => false))
  let flipped := flipAt textL9 (textL9.size - 1) 1
  fails := fails + (← expect "a wrong Adler-32 is rejected"
    (isMalformedMsg "incorrect data check" (zd big flipped)))
  fails := fails + (← expect "block type 3 is rejected"
    (isMalformedMsg "invalid block type" (rd big (ofHex "07"))))
  fails := fails + (← expect "stored LEN/NLEN mismatch is rejected"
    (isMalformedMsg "invalid stored block lengths" (rd big (ofHex "0105000000"))))
  fails := fails + (← expect "a distance before the start is rejected"
    (isMalformedMsg "invalid distance too far back" (rd big distTooFar)))
  fails := fails + (← expect "one byte under the output size is a limit error"
    (isLimit 2999 (zd 2999 textL9)))
  fails := fails + (← expect "a raw stream over the limit is a limit error"
    (isLimit 100 (rd 100 textRaw)))
  fails := fails + (← expect "the zero bomb under a 1000-byte limit is a limit error"
    (isLimit 1000 (zd 1000 bomb)))
  fails := fails + (← expect "a stored stream over the limit is a limit error"
    (isLimit 10 (zd 10 (Deflate.zlibStored (rndOf 11 5)))))
  return fails

/-! ## Properties -/

/-- Random inputs: `(size, (distribution, seed))`. -/
def genInput : Gen (Nat × Nat × Nat) := do
  let n ← Gen.frequency (Gen.nat 300) [(3, Gen.nat 300), (2, Gen.nat 5000),
    (1, Gen.natRange 32700 33000), (1, Gen.natRange 65530 65540), (1, Gen.nat 140000)]
  let k ← Gen.oneOf (Gen.pure 256) [Gen.pure 0, Gen.pure 1, Gen.pure 2, Gen.pure 7, Gen.pure 64]
  let seed ← Gen.nat 1000000
  return (n, k, seed)

/-- Stored blocks: raw and zlib round trips (also proved: `Inflate.inflate_deflateStored`,
`Inflate.zlibDecode_zlibStored`). -/
def storedOk (i : Nat × Nat × Nat) : Bool :=
  let b := bytesOf i.1 i.2.1 i.2.2
  okEq (rd b.size (Deflate.deflateStored b)) b && okEq (zd b.size (Deflate.zlibStored b)) b

/-- The fast fixed-Huffman encoder (task 1.8), with and without LZ77, raw and zlib. -/
def fixedOk (i : Nat × Nat × Nat) : Bool :=
  let b := bytesOf i.1 i.2.1 i.2.2
  okEq (rd b.size (Deflate.deflateFixed b)) b && okEq (rd b.size (Deflate.deflateFixed b false)) b &&
    okEq (zd b.size (Deflate.zlibFixed b)) b

/-- safe-pdf's reference fixed encoder `Deflate.Ref.deflateFixed`, with and without LZ77. -/
def refOk (i : Nat × Nat × Nat) : Bool :=
  let b := bytesOf (i.1 % 20000) i.2.1 i.2.2
  okEq (rd b.size (Deflate.Ref.deflateFixed b)) b &&
    okEq (rd b.size (Deflate.Ref.deflateFixed b false)) b

/-- Corruption: `(stream, (position, mask))`; stream 0 … 4 picks a vector or an encoding of
random data. -/
def genCorrupt : Gen (Nat × Nat × Nat) := do
  let s ← Gen.nat 4
  let p ← Gen.nat 100000
  let m ← Gen.natRange 1 255
  return (s, p, m)

/-- The stream a corruption case starts from. -/
def corruptBase (s : Nat) : ByteArray :=
  match s with
  | 0 => textL9
  | 1 => textL1
  | 2 => multi
  | 3 => bomb
  | _ => Deflate.zlibFixed (bytesOf 3000 7 s)

/-- A corrupted stream decodes to an error or to at most `limit` bytes, and the counted twin
agrees with the decoder within its proved bound. -/
def corruptOk (i : Nat × Nat × Nat) : Bool :=
  let z := corruptBase i.1
  let z := flipAt z (i.2.1 % z.size) i.2.2.toUInt8
  let limit := 300000
  let w := Inflate.zlibDecodeW kind limit z
  let sizeOk := match w.1 with
    | .ok o => o.size ≤ limit
    | .error _ => true
  let same := match w.1, zd limit z with
    | .ok a, .ok b => a.data == b.data
    | .error a, .error b => a == b
    | _, _ => false
  sizeOk && same && w.2 ≤ 3360 * z.size + 3 * limit + 12163

/-- The inflate suite. -/
def suite : Suite where
  name := "Graphics.Inflate"
  run := do
    let mut fails := 0
    fails := fails + (← knownAnswers)
    fails := fails + (← dynamicStreams)
    fails := fails + (← malformed)
    fails := fails + (← checkWith "stored round trip (raw and zlib)" genInput
      (fun _ => []) storedOk (trials := 60))
    fails := fails + (← checkWith "fast fixed-Huffman encoder round trip" genInput
      (fun _ => []) fixedOk (trials := 60))
    fails := fails + (← checkWith "reference fixed-Huffman encoder round trip" genInput
      (fun _ => []) refOk (trials := 25))
    fails := fails + (← checkWith "corrupted streams: error or bounded output, twin agrees"
      genCorrupt (fun _ => []) corruptOk (trials := 200))
    return fails

end Tests.Graphics.Inflate
