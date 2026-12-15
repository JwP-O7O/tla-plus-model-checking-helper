---- MODULE TicketMutex ----
EXTENDS Naturals

CONSTANTS Procs, MaxTicket

VARIABLES pc, ticket, serving

vars == <<pc, ticket, serving>>

TypeOK ==
    /\ pc \in [Procs -> {"idle", "waiting", "crit"}]
    /\ ticket \in [Procs -> 0..MaxTicket]
    /\ serving \in 0..MaxTicket

Init ==
    /\ pc = [p \in Procs |-> "idle"]
    /\ ticket = [p \in Procs |-> 0]
    /\ serving = 0

MaxVal(f) ==
    CHOOSE m \in 0..MaxTicket :
        (/\ \A p \in Procs : f[p] <= m
         /\ \E p \in Procs : f[p] = m)

Request(p) ==
    /\ pc[p] = "idle"
    /\ LET nextTicket == MaxVal(ticket) + 1
       IN  /\ nextTicket <= MaxTicket
           /\ ticket' = [ticket EXCEPT ![p] = nextTicket]
           /\ pc' = [pc EXCEPT ![p] = "waiting"]
           /\ serving' = IF serving = 0 THEN nextTicket ELSE serving

Enter(p) ==
    /\ pc[p] = "waiting"
    /\ ticket[p] = serving
    /\ pc' = [pc EXCEPT ![p] = "crit"]
    /\ UNCHANGED <<ticket, serving>>

Exit(p) ==
    /\ pc[p] = "crit"
    /\ pc' = [pc EXCEPT ![p] = "idle"]
    /\ ticket' = [ticket EXCEPT ![p] = 0]
    /\ serving' = IF \E q \in Procs : q # p /\ pc[q] = "waiting"
                   THEN serving + 1
                   ELSE 0

ResetTickets ==
    /\ \A p \in Procs : pc[p] = "idle"
    /\ serving = 0
    /\ UNCHANGED vars

Next ==
    \/ \E p \in Procs : Request(p) \/ Enter(p) \/ Exit(p)
    \/ ResetTickets

Spec ==
    Init /\ [][Next]_vars /\ \A p \in Procs : WF_vars(Enter(p)) /\ WF_vars(Exit(p))

MutualExclusion ==
    \A p, q \in Procs : (pc[p] = "crit" /\ pc[q] = "crit") => p = q

EventualEntry ==
    \A p \in Procs : (pc[p] = "waiting") ~> (pc[p] = "crit")
====
