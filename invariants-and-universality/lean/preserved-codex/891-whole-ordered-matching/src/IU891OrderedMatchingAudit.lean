import IU891OrderedMatching

set_option autoImplicit false
open IU891 IU891.Ordered

#check @IU891.Ordered.printed_ordered_matching_8_9_1
#print IU891.Ordered.printed_ordered_matching_8_9_1
#print axioms IU891.Ordered.printed_ordered_matching_8_9_1

set_option pp.universes true in
set_option pp.explicit true in
#check @IU891.Ordered.printed_ordered_matching_8_9_1

#check (printed_ordered_matching_8_9_1 : ∀ M : IU823FO.Model, IU823FO.AD M →
  ∀ W T : Word M, (∃ F, Realizes M W.outcomes W.full T.outcomes T.full F) ↔
    ∃ R C, Matching W T R C)
#print OrderedMatching
#print Word
#print Word.full
#print Word.rows
#print Word.par
#print Word.site
#print Word.cat
#print Word.outcomes
#print Matching
#print Realizes
#print RandomAt
#print IU881.lists
