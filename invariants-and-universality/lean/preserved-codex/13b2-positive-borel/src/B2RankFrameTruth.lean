import B2RankPairTruth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}


open IU13B1.Large
variable {κ : V.obj}
variable (h : Inaccessible V κ) (v : levels V κ H)
local notation "W₁" => rankModel h v

theorem upper_frame_truth {U A : (W₁).obj} {s : SharpTruthFrame W₁ U A}
    (r : markedFrame W₁ s) : ∃ z : SharpTruthFrame V U.val A.val,
      markedFrame V z ∧ z.C = s.C.val ∧ z.E = s.E.val ∧ z.S = s.S.val := by
  obtain ⟨⟨P,t⟩,e⟩ := r
  have m := sharp_actual_rank_map_space_read h v (W₁).omega U s.E e
  have c := sharp_actual_rank_literal_syntax h v _ _ _ _ _ _ _ _ _ _ t
  let get (Z : (W₁).obj) {x : V.obj} (i : V.mem x Z.val) : (W₁).obj :=
    ⟨x,sharp_actual_rank_member h v Z i⟩
  refine ⟨⟨s.C.val,s.E.val,s.D.val,s.Rank.val,s.EL.val,s.ER.val,s.ML.val,s.MR.val,
    s.Mk.val,s.Fl.val,s.Fr.val,s.Bdy.val,s.A.val,s.L.val,s.R.val,s.Q.val,s.H.val,s.S.val,
    (sharp_actual_rank_product h v _ _ _).mp s.nodes,fun a => (m a).mp,?_,
    (RankSets.map_iff h v _ _ _).mp s.ranking,
    sharp_actual_rank_decoded_children h v _ _ _ _ _ s.ranking s.children,?_,?_,
    upper_frame_link h v _ _ _ s.left,upper_frame_link h v _ _ _ s.right,
    upper_frame_body h v s,sharp_actual_rank_tarski_table h v _ _ _ _ _ _ _ s.truth⟩,
    ⟨⟨P.val,c⟩,m⟩,rfl,rfl,rfl⟩
  · intro g y i j
    obtain ⟨b,w,f⟩ := s.closure (get s.E i) (get U j) i j
    exact ⟨b.val,w,(sharp_actual_rank_assignment_push h v _ _ _).mp f⟩
  · intro p
    constructor
    · intro a
      obtain ⟨o,c₀,b,ec,l⟩ := (s.atomic (get s.A a)).mp a
      exact ⟨o,c₀.val,b.val,congrArg Subtype.val ec,
        (sharp_actual_rank_decoded_atoms h v _ _ _ _ _ _ _ _).mp l⟩
    rintro ⟨o,i,b,d,l⟩
    obtain ⟨i₀,b₀,rfl,rfl,ex⟩ := upper_pair_fields h v (get s.D o) d
    exact (s.atomic (get s.D o)).mpr ⟨o,i₀,b₀,ex,
      (sharp_actual_rank_decoded_atoms h v s.EL s.ER s.ML s.MR s.Mk A i₀ b₀).mpr l⟩
  intro p
  constructor
  · intro a
    obtain ⟨o,c₀,b,u,ec,l⟩ := (s.quant (get s.Q a)).mp a
    exact ⟨o,c₀.val,b.val,u.val,congrArg Subtype.val ec,l⟩
  rintro ⟨o,i,b,u,d,l⟩
  obtain ⟨i₀,b₀,rfl,rfl,ex⟩ := upper_pair_fields h v (get s.D o) d
  exact (s.quant (get s.D o)).mpr
    ⟨o,i₀,b₀,⟨u,RankSets.pair_range_in h v s.Bdy l⟩,ex,l⟩

end IU13B2.Dyadic.InternalTree.Loom
