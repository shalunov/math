import MartinLR.RankBridge

/-! The stronger ordering assertion from the manuscript permits a
hyperarithmetic oracle for the ordering alone. No LR inequality or
oracle for a stream is used to obtain its fixed-order form. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal AboveJump cone_cofinal)
open FirstJump.Minima.Internal (LexLE RandomMinimum EffectivelyClosed uniform_of_le vanLambalgen)
noncomputable section
namespace MartinLR
open Classical Computes Hyp
universe u
variable {M : Model.{u}} {x a m o K B : Real M} {P : Real M → Prop} {F : Real M → M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {y z t r A : Real M} {Γ : Type u} {C : Ctx M Γ} {X Y : Γ → Real M}
open Weighted (Ranked)

def HasOrder (F : Real M → M.obj) (x B : Real M) :=
  ∃ A r, F x = degree A ∧ TLe r A ∧ MartinLof x r ∧ Ranked x B r

def HypOrder (x r : Real M) := ∃ B, HYP x B ∧ Ranked x B r

theorem order_source (f : DegreeMap F) : PairD M (HasOrder F) := by
  intro Γ C X B x b
  apply D.exR
  apply D.exR
  let a := (RV.view (V.last C)).up
  let r := RV.view (V.last C.up)
  exact ((f.1.graph x.up.up).eq (V.degree a)).and
    ((D.TLe r a).and ((mlD x.up.up r).and (Weighted.rankedD x.up.up b.up.up r)))

theorem order_source_inv (f : DegreeMap F) (e : degree x = degree y)
    (p : HasOrder F x B) : HasOrder F y B := by
  obtain ⟨A,r,v,d,t,q⟩ := p
  have u := ((degree_eq _ _).mp e).2
  exact ⟨A,r,(f.2.2 _ _ e).symm.trans v,d,random_down u t,q.lower u⟩

theorem fixed_weights (ad : AD M) (f : DegreeMap F) (u : Cofinal (RankedAt HypOrder F)) :
    ∃ K, Full K ∧ OnCone (fun x => TLe K x ∧ RankedAt (RankOrder K) F x) := by
  have c : Cof (fun x => ∃ B, HasOrder F x B ∧ HYP x B) := by
    intro b
    obtain ⟨x,l,A,r,e,d,t,B,p,q⟩ := u b
    exact ⟨x,l,B,⟨A,r,e,d,t,q⟩,p⟩
  obtain ⟨K,k,h⟩ := Hyp.fixed_cone ad (P:=HasOrder F) (order_source f)
    (fun _ _ e _ => order_source_inv f e) c
  refine ⟨K,k,cone_map h ?_⟩
  rintro x ⟨l,B,⟨A,r,e,d,t,q⟩,v,_⟩
  exact ⟨l,A,r,e,d,t,q.upper v⟩

theorem weighted_shift_source (ad : AD M) (f : DegreeMap F)
    (a : OnCone (FirstJump.Internal.Above F)) (p : OnCone (Preserves F))
    (q : Cofinal (RankedAt HypOrder F)) :
    OnCone (Raises F) ∧ ∃ K, Full K ∧
      OnCone (fun x => TLe K x ∧ RankedAt (RankOrder K) F x ∧ FreshAt K F x) := by
  obtain ⟨K,k,h⟩ := fixed_weights ad f q
  refine ⟨strict_of_ranks ad f a q,K,k,cone_map (onCone_inter h (onCone_inter a p)) ?_⟩
  rintro x ⟨⟨l,z⟩,u,r⟩
  exact ⟨l,z,fresh_at u r z⟩

theorem stream_hyp_order (k : Full K) (p : StreamAt (Upper K) F x) :
    RankedAt HypOrder F x := by
  obtain ⟨A,B,r,e,_,d,h,_,u,_,s,_⟩ := p
  exact ⟨A,r,e,d,h,hierarchy K x,⟨K,u.1,k.1,TLe.refl _⟩,Weighted.ranked_fixed u.2.2 s⟩

end MartinLR
