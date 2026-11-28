# Optimal box-trading schedules at four odd orders

JetfiRex asks whether, for every odd $n\ge5$, each of $n$ distinct tokens can visit all $n$ labelled boxes in exactly $\binom n2$ trades. Each trade exchanges the contents of two boxes. Initially there are $n$ token–box incidences, and a trade introduces at most two. This gives the lower bound $\binom n2$. JetfiRex reports equality at 5, 7 and 9, supplies an even construction, and observes multiplicative closure. Alexander H gives an explicit five-box schedule and an upper bound $\binom n2+(n-1)/2$ for odd orders in the cross-post. [MathOverflow question](https://mathoverflow.net/questions/510979) · [Math Stack Exchange question and answer](https://math.stackexchange.com/questions/5134286)

## Finite certificates

The supplied schedules attain the lower bound at 11, 13, 15 and 17. A two-letter entry exchanges the contents of the **fixed boxes** with those labels. Initially box A contains token A, box B contains token B, and so on. Repeated trades between the same pair of boxes are permitted. The certificate contains respectively 55, 78, 105 and 136 trades. The replay records all 121, 169, 225 and 289 incidences. Run `python3 search/Misc/trading_box_schedules.py` from the repository root. [Certificates](trading_box_schedules.cert) · [Checker](trading_box_schedules.py)

The search selected a box and a token that had never visited it. It traded successive missing tokens into the box, reserving the selected token for last. It then walked the selected token through all its remaining boxes and ended at the selected box. Once the box and token were complete, both could be removed from subsequent search. Ordinary backtracking finished the remaining trades. A necessary pruning condition is that a complete box must contain a complete token and conversely. A second condition is that the unfinished tokens admit distinct final boxes among their unvisited boxes. The certificates independently establish existence regardless of the search choices.

The certificate file also gives upper bounds of 173, 211 and 255 trades at orders 19, 21 and 23. Their incidence lower bounds are 171, 210 and 253. A second integer on a certificate header gives the excess above the lower bound. To obtain these schedules, the search continued an efficient prefix by exchanging unfinished tokens until every missing incidence appeared. Their exact minima remain undetermined here.

## Earliest possible completion of a token and a box

Call a prefix efficient if both moved tokens enter a previously unvisited box at every trade. Suppose an efficient prefix ends with a token $t$ arriving at a new box $B$, and at that point $t$ has visited all boxes and $B$ has received all tokens. Prior to this last trade, $t$ had made $n-2$ trades and $B$ had participated in $n-2$ trades. None could have involved both $t$ and $B$, since their first encounter was the last trade. The prefix therefore has at least $2n-3$ trades.

For every $n\ge4$ this simultaneous completion is attainable in an efficient prefix of exactly that length. First exchange box 1 successively with $2,3,\ldots,n-1$. Then walk token $n$ from box $n$ down through $n-1,n-2,\ldots,1$. After the first sweep, box 1 holds token $n-1$ and each box $j$ with $2\le j\le n-1$ holds token $j-1$. During the descending walk the ordinary token displaced from box $j\ge2$ goes to $j+1$, a new box for it. In the final trade token $n-1$ moves from box 1 to box 2, which it has not visited because $n\ge4$. At that time token $n$ has met every box, and box 1 has met every token. This proves the prefix assertion for all orders $n\ge4$. Extending such a prefix to a full schedule adds a further requirement.

## An obstruction to increasing the order by one

Fix a schedule that covers all incidences on $m\ge2$ old boxes in $\binom m2$ trades. Interleaving trades incident with a new box cannot yield a schedule that covers all incidences on $m+1$ boxes in $\binom{m+1}2$ trades. The claim allows the new-box trades to occur anywhere. The ordered list of old-box trades stays fixed.

To prove it, follow the $m$ trajectories of the old schedule, each starting at a different old box. Every trajectory goes through all old boxes without revisiting one after leaving it. The new schedule preserves these trajectories between trades involving the new box. Exactly $m$ trades involve the new box. The first puts the new token on some trajectory $P$. The new token can never move back into the new box, so it follows $P$ to the end. To visit every old box it must enter $P$ before the first movement of $P$. Write $b$ for the starting box of $P$. The displaced token has therefore visited only $b$ and the new box.

The second trade involving the new box puts that displaced token on some trajectory $Q\ne P$. It has already visited the new box and so stays on $Q$ to the end. Its suffix of $Q$, starting at the point of entry, must visit precisely the old boxes other than $b$. As $Q$ itself visits all old boxes without repetition, the omitted initial part of $Q$ consists exactly of $b$. Thus $Q$ and $P$ have the same initial box, contradicting the distinct starts.

The general odd-order question remains open in this investigation.

## Independent internal review

The reviewer replayed the four certificates by following the inverse permutation from each token to its successive boxes. They checked the source allows repeated use of a box pair and confirmed the four lower-bound lengths. In the obstruction, the reviewer found that the word “optimal” alone incorrectly included the four-trade minimum at order three. In fact AB, AC, AC, BC extends the minimum schedule AB on two boxes. The corrected obstruction explicitly requires equality in the incidence lower bound at both orders. The reviewer accepted the amended proof and independently exhausted all ordered schedules meeting the lower bound for three, four and five labelled boxes. None of the 48 schedules at order four or 240 at order five retained coverage after removing a box and all its trades. There were no such schedules at order three.

The reviewer checked the disjointness count for the earliest simultaneous completion and the final displaced token in the explicit construction. At order three that token would revisit box 2. Independent replay verified every prefix from order 4 through 512, and exhaustive search gave earliest steps 5 and 7 at orders 4 and 5. The prefix theorem passed internal review.

Independent replay of the upper-bound blocks at 19, 21 and 23 counted 361, 441 and 529 distinct incidences, with 4, 2 and 4 repeated arrivals respectively.
