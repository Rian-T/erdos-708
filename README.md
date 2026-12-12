# Erdős 708

[Paper](paper/Erdos708.pdf) · [Lean proof](formal/Erdos708.lean) · [Verification](formal/README.md) · [Credits and related work](formal/SOURCES.md)

I worked on [Erdős problem 708](https://www.erdosproblems.com/708) with GPT Astra 6.3. I’m sharing the argument and the Lean files so others can check them. Corrections and missing references are welcome.

Let $A$ be a set of $n$ distinct positive integers at most $X$. Every interval $I$ of $X$ consecutive integers contains a subset $B$ such that

$$
|B| \le 2n \qquad\text{and}\qquad \prod_{a\in A}a \mid \prod_{b\in B}b.
$$

Taking $X=\max A$ gives $g(n)\le 2n$ for every $n$.

The argument draws on work by [Haoyu Chen](https://github.com/chy4pro/erdos-708-explicit-upper-bounds) and [C. Bergström](https://github.com/pathscale/erdos-708-asymptotic). It builds directly on [begcdn’s asymptotic proof](https://github.com/begcdn/erdos-708/tree/bb2a4ae9851a5fb7dca7388cc872395f7dbbe42f) and adapts parts of its Lean code.

[John Tripodo](https://github.com/jjtripodo-lgtm/erdos-708-unrestricted) has also published a Lean development for the same bound. [DenisUkranian](https://github.com/DenisUkranian/erdos-708-research/tree/312cc19f871f36a9d379fa8df360a399ad61457c) has posted a draft proposing $2n-1$ for positive $n$.

## Check the proof

With Git, Python 3.10+ and [elan](https://github.com/leanprover/elan) installed, run

```sh
cd formal
python3 restore.py
lake exe cache get
python3 verify.py
```

`restore.py` reconstructs nine adapted modules from a pinned revision of begcdn’s repository. For the six additional proof replays, use `python3 verify.py --replay` in the last step.

AI systems produced the argument, formalization and write-up. I directed the work and haven’t personally verified the mathematics.
