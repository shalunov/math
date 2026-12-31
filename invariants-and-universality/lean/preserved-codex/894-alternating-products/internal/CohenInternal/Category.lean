import CohenInternal.Lottery
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R V Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

open IU823FO.Machine (Smallest)
open FirstJump.Prescribed.Internal (OneGeneric)

theorem trial (p : Op M) :
    ∃ q, ∀ X R, run p X = graph R → ∀ v, Hits q X v ↔ InCyl R v := by
  obtain ⟨q,t⟩ := test_dep p (Consumer.queriesPC ident)
  refine ⟨q,fun X R h v => ?_⟩
  rw [← t]
  simp only [h,Consumer.queries_spec]

theorem offer_exists (A : Real M) (q : Op M) (b n : N M) (g : InCyl G b)
    (e : ∀ v, Hits q (graph (join A G)) v ↔ InCyl R v) :
    ∃ t, Smallest (Offer A q n b) t := by
  have c : LocalPred M (Offer A q n b) := (offer_check A q (kon n) (kon b) ident).localPred
  refine ⟨_,min_spec c ?_⟩
  let v := Cyl R (plus (S (S n)) b)
  obtain ⟨t,w,h,l⟩ := (cert_spec A q v G).mp ((e _).mpr (own _ _))
  let u := Cyl G (plus (lo b) (lo w))
  have d : Agree G (sample u) (plus (lo b) (lo w)) := agreeCyl (sample_mem _)
  refine ⟨cp v (cp u (cp w t)),?_⟩
  simp only [Offer,lo_cp,hi_cp]
  exact ⟨lo_tab _ _,g.transfer (d.mono (leP _ _)),l.transfer (d.mono (leQ _ _)),h⟩

def selectedWord (t : N M) := lo (hi (hi t))

theorem selected_hit (g : OneGeneric A G) (a : Enumerates (select A q selectedWord) W)
    (e : ∀ v, Hits q (graph (join A G)) v ↔ InCyl R v) (n : N M) :
    OpenAt W n G := by
  rcases g _ _ (select_pc A q ident.right.right.left) a n with v | ⟨k,b⟩
  · exact v
  obtain ⟨t,s⟩ := offer_exists A q (Cyl G k) n (own _ _) e
  exact (b _ (agreeCyl s.1.2.1) ⟨_,(chosen a _ _).mpr ⟨_,_,s,rfl⟩,s.1.2.2.1⟩).elim

/-- Empty preceding tuple, with arbitrary internal program codes. -/
theorem no_random (g : OneGeneric A G) (c : TLe R (join A G)) : ¬MartinLof A R := by
  intro m
  obtain ⟨p,r⟩ := below_graph c
  obtain ⟨q,s⟩ := trial p
  have u := s _ _ r
  have k : Computes (bit A) (select A q lo) := select_pc A q ident.left
  obtain ⟨W,a⟩ := represents k.1
  obtain ⟨n,h⟩ := m _ _ k a (selected_sparse a).budget
  have l : Computes (bit A) (select A q selectedWord) := select_pc A q ident.right.right.left
  obtain ⟨U,f⟩ := represents l.1
  obtain ⟨w,j,y⟩ := selected_hit g f u n
  obtain ⟨b,t,z,rfl⟩ := (chosen f _ _).mp j
  exact h ⟨_,(chosen a _ _).mpr ⟨_,_,z,rfl⟩,
    (u _).mp ((cert_spec _ _ _ _).mpr ⟨_,_,z.1.2.2.2,y⟩)⟩

def Category (A B G : Real M) :=
  ∀ V S, TLe V (join B G) → TLe S (join B G) →
    MartinLof (join A V) S → TLe (join V S) B

theorem category_empty (g : OneGeneric A G) : Category A A G := by
  intro V S _ h r
  exact (no_random g h fun f W u => r f W (Computes.trans (join_l _ _) u)).elim

end CohenWords.Internal
