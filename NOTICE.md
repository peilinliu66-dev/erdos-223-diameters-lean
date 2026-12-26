# Sources and attribution

The additional proofs are in [DiameterPairs](DiameterPairs) and [Solution.lean](Solution.lean). They are the work of [peilinliu66-dev](https://github.com/peilinliu66-dev) with AI assistance. Third-party results and definitions are credited below.

## Imported proofs

The Git submodule [upstream](https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e) selects the original sources in `src/latest/ErdosProblems/Erdos223` and `src/latest/Wikipedia` at revision `8822f7ddef30fadbd92e1c6ab4ed897af356af5e`. Only a reference to that revision is stored in this repository. The upstream [entry point](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos223.lean) credits Konrad J. Swanepoel for the informal work and Codex and GPT-5.6 Sol for formalization. It records the Formal Conjectures attribution. The companion project uses its own entry point at [Solution.lean](Solution.lean).

The imported material includes the diameter graph, classical low-dimensional and limiting results, the even cases, construction lower bounds, the dimension-seven counterexample, geometric and stability lemmas, and the topological proofs used in the spatial case. In particular, the Jordan curve files credit [rkirov/jordan_pick](https://github.com/rkirov/jordan_pick/tree/b141748187099368d1b564de5fc6601026255378) and the Schoenflies files credit Álvaro Begué.

[Upstream license notice](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/LICENSE)

> Some files in this repository are from external sources and are
> licensed under the Apache License, Version 2.0.  You may obtain a copy
> of the License at
>
> https://www.apache.org/licenses/LICENSE-2.0

The [Apache 2.0 text](LICENSES/Apache-2.0.txt) accompanies the files covered by that license. See the individual source headers for their respective notices.

## Additional development

[DiameterPairs](DiameterPairs) and [Solution.lean](Solution.lean) contain the additional proofs and the final theorem. The five definitions of the unordered-pair model in [Unordered.lean](DiameterPairs/Unordered.lean) are adapted from [Formal Conjectures 223](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/223.lean), copyright 2026 The Formal Conjectures Authors, Apache 2.0. The correspondence with the graph model is proved locally.

The seven-dimensional expression was already stated by [Tyler Wildberger](https://github.com/TWildberger/erdos-223-diameter-pairs-lean/blob/d7d3f51d8c5ebb9248c207b9f006f13ee977190f/Erdos223Proofs/SevenDisproof.lean#L61-L68). The earlier [shifted-circle construction](https://github.com/plby/lean-proofs/blob/6685c10070054bc15bc82fbd18b109a8919720a0/src/latest/ErdosProblems/Erdos223/SevenCounterexample.lean) gives a family of counterexamples to the published formula. The [manuscript](https://github.com/peilinliu66-dev/erdos-223-diameters/blob/main/diameter-all.pdf) gives mathematical references and describes the remaining arguments.

OpenAI Codex assisted substantially with the mathematics, formal proofs and manuscript.
