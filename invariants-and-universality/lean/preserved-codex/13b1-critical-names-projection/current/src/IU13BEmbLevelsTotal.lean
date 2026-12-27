import IU13BEmbLevels

/-! All levels exist in the supplied ordinary model. The final value is
the union of the powersets of the earlier values, including at zero.
Foundation applies to the internal cut of failed initial segments. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {a b θ H F x y D W : M.obj}

namespace Emb.Hierarchy

theorem next_set (m : M.Map F a W) :
    ∃ V, ∀ x, M.mem x V ↔ ∃ i, M.mem i a ∧ M.sub x (M.app F i) := by
  obtain ⟨V,r⟩ := M.cut (M.power (M.sUnion W)) (push a (M.env F))
    (fun s => ∃ i u, M.mem i (s 1) ∧ M.atPair (s 2) i u ∧ M.sub (s 0) u)
    (by int16410)
  change ∀ x, M.mem x V ↔ M.mem x (M.power (M.sUnion W)) ∧
    ∃ i u, M.mem i a ∧ M.atPair F i u ∧ M.sub x u at r
  refine ⟨V,fun x => (r x).trans ?_⟩
  constructor
  · rintro ⟨_,i,u,ia,e,s⟩
    exact ⟨i,ia,by rwa [map_at m e]⟩
  · rintro ⟨i,ia,s⟩
    refine ⟨(M.laws.power_spec _ _).mpr ?_,i,_,ia,(m.2 _ ia).2,s⟩
    exact fun z kz => (M.laws.union_spec _ _).mpr ⟨_,(m.2 _ ia).1,s _ kz⟩

theorem extend_map (m : M.Map F a W) (V : M.obj) :
    ∃ H, M.Map H (M.succ a) (M.adjoin W V) ∧
      (∀ i, M.mem i a → M.app H i = M.app F i) ∧ M.app H a = V := by
  obtain ⟨H,h⟩ := M.relate (M.succ a) (M.adjoin W V) (push a (push V (M.env F)))
    (fun s => (s 0 = s 2 ∧ s 1 = s 3) ∨ (M.mem (s 0) (s 2) ∧ M.atPair (s 4) (s 0) (s 1)))
    (by int16410)
  change M.Rel (M.succ a) (M.adjoin W V) H
    (fun i z => (i = a ∧ z = V) ∨ (M.mem i a ∧ M.atPair F i z)) at h
  obtain ⟨u,hu,r⟩ := select h (fun i hi => by
    rcases (M.mem_succ _ _).mp hi with l|rfl
    · exact ⟨_,(M.adjoin_iff _ _ _).mpr (.inl (m.2 _ l).1),.inr ⟨l,(m.2 _ l).2⟩⟩
    · exact ⟨V,(M.adjoin_iff _ _ _).mpr (.inr rfl),.inl ⟨rfl,rfl⟩⟩)
  refine ⟨_,hu,fun i hi => ?_,((r a (at_top _ _)).resolve_right (fun k => not_self M _ k.1)).2⟩
  rcases r i (below_top hi) with ⟨rfl,_⟩|⟨_,t⟩
  · exact (not_self M _ hi).elim
  · exact (map_at m t).symm

theorem step (o : M.Ordinal a) (ih : ∀ i, M.mem i a → ∃ x, Last M i x) :
    ∃ H, levels M a H := by
  obtain ⟨F,W,m,v⟩ := collect o ih
  obtain ⟨V,t⟩ := next_set m
  obtain ⟨H,h,r,e⟩ := extend_map m V
  refine ⟨H,⟨_,h⟩,fun i hi x => ?_⟩
  have c : M.mem x (M.app H i) ↔ ∃ b, M.mem b i ∧ M.sub x (M.app F b) := by
    rcases (M.mem_succ _ _).mp hi with l|rfl
    · rw [r i l]
      exact previous o v l x
    · rw [e]
      exact t x
  rw [c]
  exact exists_congr fun b => and_congr_right fun bi => by rw [r b (below_le o hi bi)]

end Emb.Hierarchy

open Emb.Hierarchy

theorem levels.exists_of_ordinal (o : M.Ordinal θ) : ∃ H, levels M θ H := by
  obtain ⟨B,q⟩ := M.cut (M.succ θ) (M.env θ) (fun s => ¬ ∃ z, Last M (s 0) z)
    ((D.some (R := fun s z => Last M (s 0) z) (dLast M 1 0)).neg)
  change ∀ i, M.mem i B ↔ M.mem i (M.succ θ) ∧ ¬ ∃ z, Last M i z at q
  apply Classical.byContradiction
  intro bad
  have f : M.mem θ B := by
    refine (q _).mpr ⟨at_top _ _,?_⟩
    rintro ⟨_,m⟩
    obtain ⟨H,h,_⟩ := (last_iff o).mp m
    exact bad ⟨H,h⟩
  obtain ⟨b,hb,low⟩ := M.laws.foundation B (nonempty_set f)
  obtain ⟨l,n⟩ := (q b).mp hb
  have ob := ordinal_le o l
  obtain ⟨H,h⟩ := step ob (fun i hi =>
    Classical.byContradiction fun u => low i hi ((q _).mpr ⟨below_top (below_le o l hi),u⟩))
  exact n ⟨_,(last_iff ob).mpr ⟨H,h,rfl⟩⟩

end IU13B1.Large
