import Tests.Driver.Audio

/-! Entry point of `tests-sound-client`, the client that `scripts/test-audio.sh` starts many
times. It is a program of its own because `tests` needs over a second to set up its suites. -/

/-- Follows the commands on standard input (`Tests.Driver.Audio.client`). -/
def main : IO UInt32 := Tests.Driver.Audio.client
