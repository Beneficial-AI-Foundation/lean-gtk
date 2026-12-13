# Bundled TrueType fonts

The static faces and licences are unmodified release files, checked into the repository so builds and tests work offline. Both families use the SIL Open Font License 1.1.

| Release | Archive entries | Licence |
|---|---|---|
| [Inter 4.1](https://github.com/rsms/inter/releases/download/v4.1/Inter-4.1.zip) | `extras/ttf/Inter-{Regular,Medium,SemiBold,Bold,Italic}.ttf` | `LICENSE.txt` → [Inter-OFL.txt](Inter-OFL.txt) |
| [JetBrains Mono 2.304](https://github.com/JetBrains/JetBrainsMono/releases/download/v2.304/JetBrainsMono-2.304.zip) | `fonts/ttf/JetBrainsMono-Regular.ttf` | `OFL.txt` → [JetBrainsMono-OFL.txt](JetBrainsMono-OFL.txt) |

Run `scripts/fetch-fonts.sh --check` for offline verification against [SHA256SUMS](SHA256SUMS). Without arguments the script downloads the relevant archive for any missing or changed file and restores the pinned copy. Use `--fetch` to recheck both downloads and all selected members.

The script verifies each ZIP against [ARCHIVE-SHA256SUMS](ARCHIVE-SHA256SUMS) before opening it. The initial archive digests were checked against the [Inter](https://github.com/Homebrew/homebrew-cask/blob/599c9c7f4888cbb4b092fa4d8eb4c72bd2e590fb/Casks/font/font-i/font-inter.rb) and [JetBrains Mono](https://github.com/Homebrew/homebrew-cask/blob/599c9c7f4888cbb4b092fa4d8eb4c72bd2e590fb/Casks/font/font-j/font-jetbrains-mono.rb) Homebrew casks.
