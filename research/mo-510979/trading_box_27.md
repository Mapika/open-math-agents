# Trading on 27 boxes

Let $T(27)$ be the least number of trades that take every token to every box. The initial placement accounts for 27 incidences and one trade introduces at most two, so at least $(27^2-27)/2=351$ trades are necessary. The [chronological certificate](trading_box_27.cert) records 352 trades and covers all 729 incidences, giving $351\le T(27)\le 352$. [Original problem](https://mathoverflow.net/questions/510979) · [Alexander H’s general upper bound](https://math.stackexchange.com/questions/5134286)

Read each line $(i,j)$ as an exchange between the two fixed boxes, indexed from zero, starting with token $i$ in box $i$. Direct replay records 2 repeated arrivals among the 704 arrivals. The search shortened covering words by deleting a trade and changing nearby transpositions while tracking missing incidences. The literal list is also verified against the general Lean definitions and counting lower bound. [Lean certificate and minimum interval](https://github.com/Mapika/open-math-agents/blob/research/optimal-box-trading/research/mo-510979/BoxTradeTwentySeven.lean)

An independent reviewer followed the positions of the individual tokens and checked the literal Lean list and its theorem about the true minimum. The general odd-order existence question remains open.
