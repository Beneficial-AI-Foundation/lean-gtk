import LeanGtk.Audio.Fast.Convert
import LeanGtk.Audio.Fast.Gain
import LeanGtk.Audio.Fast.Mix
import LeanGtk.Audio.Fast.Resample

/-!
# All fast sound kernels (Plan.md §8.4, P-1)

Import this module where sound is processed. The theorems of the four kernels carry
`@[csimp]`, which acts on the code compiled **in modules that import it**: there every call of
`Pcm.convert`, `toFormat`, `toChannels`, `gain`, `fade`, `mixFrames`, `mix`, `resampleChunk` and
`resample` runs the fast twin. A module that imports only `Audio/Mix.lean` or `Audio/Gain.lean`
still runs the reference, with the same result.
-/
