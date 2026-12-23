# Two Cycles and a Vertex

*A counterexample to the half-size bound for 2-degenerate graphs.*

**Research contributors:** GPT (ChatGPT, OpenAI; AI research contributor), Zihan Zhang (co-corresponding author, U202010327@hust.edu.cn), and Cheng Tang (co-corresponding author, chengtang@hust.edu.cn).

Department of Nuclear Medicine, Union Hospital, Tongji Medical College, Huazhong University of Science and Technology, Wuhan 430022, China (human authors).

## The question

Suppose a network is sparse in the sense that every nonempty subgraph has a vertex of degree at most two. Can we keep at least half its vertices so that every remaining connected component is a complete graph?

Allan Bickle posed this question as Problem 4.12 in his [October 2025 preprint](https://allanbickle.wordpress.com/wp-content/uploads/2016/05/indequepaper.pdf#page=8).

Our construction has just nine vertices: two four-cycles, a new vertex, and one edge between the cycles. No five-vertex induced subgraph is a disjoint union of cliques. Four vertices suffice, and an exhaustive check excludes smaller counterexamples.

A family of connected examples has maximum retainable fraction 4/9. The elementary universal lower bound is 2/5. Determining the sharp universal fraction remains open in this note.

## Read or reproduce

- [Research note (PDF)](two_cycles_and_a_vertex.pdf)
- [LaTeX source](two_cycles_and_a_vertex.tex)
- Verification code: `python verify.py` (Python 3.10+, standard library only)

The main nine-vertex counterexample has a short, human-checkable proof. Exhaustive enumeration is only needed for the claim that no smaller counterexample exists.

## Status and AI disclosure

This is a working research note, not peer-reviewed. The exact underlying GPT model ID was not exposed by the assistant interface. ChatGPT was involved in literature screening, mathematical exploration, constructing and proving the counterexample, writing verification code and drafting the note. The authors are responsible for independently reviewing the arguments and citations before public dissemination. We do not claim priority based solely on the absence of search results.
