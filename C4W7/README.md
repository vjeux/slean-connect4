# From wugang6812's proof

The files in this folder are from [wugang6812/seven-column-connect-four](https://github.com/wugang6812/seven-column-connect-four), version 1.0.0, unchanged. They're under
the MIT license in [LICENSE](LICENSE). 57 of them are written by hand, about 20,100 lines. The files in `Certs/` are what the exporters in that
repository write for 18 of its 61 strategies, with 653,092 positions.

They prove two cases of the boards with seven columns and an even number of rows, from 14 rows on: the second player leaves the middle column after 11 discs or more, and
the middle column is full ([Stage123Certs.lean](Stage123Certs.lean)). [Seven/Borrowed.lean](../Seven/Borrowed.lean) carries them over to our rules, and
[Seven/Even.lean](../Seven/Even.lean) puts them together with the other cases, which are our own.
