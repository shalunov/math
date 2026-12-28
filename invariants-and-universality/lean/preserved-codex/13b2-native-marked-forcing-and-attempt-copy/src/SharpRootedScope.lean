import SharpTruthFiniteSupport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

def sharpCodeScope (V : ZFCModel.{0}) (L R H At C b Ω : V.obj) : Prop :=
  V.mem b Ω ∧ ∀ i, V.mem i C → V.mem i b ∧
    (∀ j, V.atPair L i j ∨ V.atPair R i j ∨ V.atPair H i j → V.mem j C) ∧
    (∀ k, V.atPair At i k → V.mem k b)

private def join (V : ZFCModel.{0}) (A B : V.obj) := V.sUnion (V.pair A B)
private theorem in_join {V : ZFCModel.{0}} (A B i : V.obj) :
    V.mem i (join V A B) ↔ V.mem i A ∨ V.mem i B := by
  change V.mem i (V.sUnion (V.pair A B)) ↔ _
  rw [V.laws.union_spec]
  constructor
  · rintro ⟨Y,hY,hy⟩
    rcases (V.laws.pair_spec _ _ _).mp hY with rfl|rfl
    · exact .inl hy
    · exact .inr hy
  · rintro (a|b)
    · exact ⟨A,(V.laws.pair_spec _ _ _).mpr (.inl rfl),a⟩
    · exact ⟨B,(V.laws.pair_spec _ _ _).mpr (.inr rfl),b⟩

variable {V : ZFCModel.{0}} {L R H At : V.obj}

private theorem merge_scope {C D c d : V.obj}
    (hC : sharpCodeScope V L R H At C c V.omega)
    (hD : sharpCodeScope V L R H At D d V.omega) :
    ∃ b, sharpCodeScope V L R H At (join V C D) b V.omega := by
  rcases V.omega_ord.2.2 c d hC.1 hD.1 with eq|lt|gt
  · subst d
    refine ⟨c,hC.1,?_⟩
    intro i hi
    rcases (in_join _ _ _).mp hi with m|m
    · obtain ⟨h,f,g⟩ := hC.2 i m
      exact ⟨h,fun j e => (in_join _ _ _).mpr (.inl (f j e)),g⟩
    · obtain ⟨h,f,g⟩ := hD.2 i m
      exact ⟨h,fun j e => (in_join _ _ _).mpr (.inr (f j e)),g⟩
  · refine ⟨d,hD.1,?_⟩
    intro i hi
    rcases (in_join _ _ _).mp hi with m|m
    · obtain ⟨h,f,g⟩ := hC.2 i m
      have up := V.omega_ord.2.1 d hD.1 c lt
      exact ⟨up i h,fun j e => (in_join _ _ _).mpr (.inl (f j e)),fun k gk => up k (g k gk)⟩
    · obtain ⟨h,f,g⟩ := hD.2 i m
      exact ⟨h,fun j e => (in_join _ _ _).mpr (.inr (f j e)),g⟩
  · refine ⟨c,hC.1,?_⟩
    intro i hi
    rcases (in_join _ _ _).mp hi with m|m
    · obtain ⟨h,f,g⟩ := hC.2 i m
      exact ⟨h,fun j e => (in_join _ _ _).mpr (.inl (f j e)),g⟩
    · obtain ⟨h,f,g⟩ := hD.2 i m
      have up := V.omega_ord.2.1 c hC.1 d gt
      exact ⟨up i h,fun j e => (in_join _ _ _).mpr (.inr (f j e)),fun k gk => up k (g k gk)⟩

/-- Every root of the internally finite-rank, finitely branching
syntax has a real internally bounded closed scope. The scope contains
all child nodes and bounds all atomic operand indices on it. -/
theorem sharp_rooted_scope {K : V.obj} (rank : V.Map K V.omega V.omega)
    (functional : ∀ T, T = L ∨ T = R ∨ T = H → ∀ i j k,
      V.atPair T i j → V.atPair T i k → j = k)
    (below : ∀ i j, V.mem i V.omega →
      (V.atPair L i j ∨ V.atPair R i j ∨ V.atPair H i j) →
      V.mem j V.omega ∧ V.mem (V.app K j) (V.app K i))
    (localOperands : ∀ i, V.mem i V.omega →
      ∃ b, V.mem b V.omega ∧ V.mem i b ∧ ∀ k, V.atPair At i k → V.mem k b) :
    ∀ i, V.mem i V.omega → ∃ C b,
      V.mem i C ∧ sharpCodeScope V L R H At C b V.omega := by
  obtain ⟨Bad,hBad⟩ := V.cut V.omega
    (push K (push V.omega (push L (push R (push H (V.env At))))))
    (fun s => ∃ i, V.mem i (s 2) ∧ V.atPair (s 1) i (s 0) ∧
      ¬ ∃ C b, V.mem i C ∧ sharpCodeScope V (s 3) (s 4) (s 5) (s 6) C b (s 2))
    (by unfold sharpCodeScope; int16410)
  change ∀ r, V.mem r Bad ↔ V.mem r V.omega ∧
    (∃ i, V.mem i V.omega ∧ V.atPair K i r ∧
      ¬ ∃ C b, V.mem i C ∧ sharpCodeScope V L R H At C b V.omega) at hBad
  intro i hi
  apply Classical.byContradiction
  intro fail
  have e := (hBad _).mpr ⟨(rank.2 i hi).1,i,hi,(rank.2 i hi).2,fail⟩
  obtain ⟨r,hr,min⟩ := V.laws.foundation Bad (nonempty_set e)
  obtain ⟨_,p,hp,rp,bad⟩ := (hBad r).mp hr
  have good_child (T : V.obj) (hT : T = L ∨ T = R ∨ T = H) :
      ∃ C b, sharpCodeScope V L R H At C b V.omega ∧
        ∀ j, V.atPair T p j → V.mem j C := by
    by_cases e : ∃ j, V.atPair T p j
    · obtain ⟨j,ej⟩ := e
      have ej' : V.atPair L p j ∨ V.atPair R p j ∨ V.atPair H p j := by
        rcases hT with rfl|rfl|rfl
        · exact .inl ej
        · exact .inr (.inl ej)
        · exact .inr (.inr ej)
      obtain ⟨hj,lt⟩ := below p j hp ej'
      have good : ∃ C b, V.mem j C ∧ sharpCodeScope V L R H At C b V.omega := by
        apply Classical.byContradiction
        intro n
        exact min _ ((map_at rank rp) ▸ lt) ((hBad _).mpr
          ⟨(rank.2 j hj).1,j,hj,(rank.2 j hj).2,n⟩)
      obtain ⟨C,b,hjC,hb⟩ := good
      exact ⟨C,b,hb,fun k ek => (functional T hT p j k ej ek) ▸ hjC⟩
    · exact ⟨V.empty,V.empty,⟨V.laws.infinity.1.1,fun x h => (V.laws.empty_spec x h).elim⟩,
        fun j h => (e ⟨j,h⟩).elim⟩
  obtain ⟨C,c,cS,Lread⟩ := good_child L (.inl rfl)
  obtain ⟨D,d,dS,Rread⟩ := good_child R (.inr (.inl rfl))
  obtain ⟨E,e,eS,Hread⟩ := good_child H (.inr (.inr rfl))
  obtain ⟨b,bS⟩ := merge_scope cS dS
  obtain ⟨q,qS⟩ := merge_scope bS eS
  let S := join V (join V C D) E
  have qS' : sharpCodeScope V L R H At S q V.omega := qS
  have read (j : V.obj) (hj : V.atPair L p j ∨ V.atPair R p j ∨ V.atPair H p j) : V.mem j S := by
    rcases hj with h|h|h
    · exact (in_join _ _ _).mpr (.inl ((in_join _ _ _).mpr (.inl (Lread j h))))
    · exact (in_join _ _ _).mpr (.inl ((in_join _ _ _).mpr (.inr (Rread j h))))
    · exact (in_join _ _ _).mpr (.inr (Hread j h))
  obtain ⟨z,hz,pz,atomBound⟩ := localOperands p hp
  have max : ∃ w, V.mem w V.omega ∧ V.sub q w ∧ V.sub z w := by
    rcases V.omega_ord.2.2 q z qS'.1 hz with eq|lt|gt
    · exact ⟨z,hz,eq.symm ▸ (fun x h => h),fun x h => h⟩
    · exact ⟨z,hz,V.omega_ord.2.1 z hz q lt,fun x h => h⟩
    · exact ⟨q,qS'.1,fun x h => h,V.omega_ord.2.1 q qS'.1 z gt⟩
  obtain ⟨w,hw,qw,zw⟩ := max
  apply bad
  refine ⟨join V (V.singleton p) S,w,(in_join _ _ _).mpr (.inl ((V.laws.pair_spec _ _ _).mpr (.inl rfl))),hw,?_⟩
  intro j hj
  rcases (in_join _ _ _).mp hj with l|l
  · have e : j = p := ((V.laws.pair_spec _ _ _).mp l).elim id id
    subst j
    exact ⟨zw p pz,fun k h => (in_join _ _ _).mpr (.inr (read k h)),fun k h => zw k (atomBound k h)⟩
  · obtain ⟨p',f,t⟩ := qS'.2 j l
    exact ⟨qw j p',fun k h => (in_join _ _ _).mpr (.inr (f k h)),fun k h => qw k (t k h)⟩

end IU13B2.Dyadic.InternalTree.Loom
