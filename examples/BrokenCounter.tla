---- MODULE BrokenCounter ----
EXTENDS Naturals

CONSTANTS Max

VARIABLES count, flag

vars == <<count, flag>>

Init == count = 0 /\ flag = FALSE

Increment == count' = count + 1

Toggle == /\ flag = FALSE
          /\ flag' = TRUE
          /\ count' = count

Next == Increment \/ Toggle

Spec == Init /\ [][Next]_vars

Bounded == count <= Max

Done == <>(flag = TRUE)
====
