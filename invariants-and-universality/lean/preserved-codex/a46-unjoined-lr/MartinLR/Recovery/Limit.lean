import MartinLR.Recovery.Order
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

variable {C : N M → Prop}

theorem ec_region (d : EffectivelyClosed x P) : Region M P := by
  obtain ⟨U,_,e⟩ := d
  exact fun a => (openR U 0 a).neg.congr fun _ => (e _).symm

theorem agree_compact (d : InternalSet C) (p : EffectivelyClosed x P)
    (h : ∀ n, ∃ r, P r ∧ ∀ i, i < n → C i → bit r i = bit m i) :
    ∃ r, P r ∧ ∀ i, C i → bit r i = bit m i := by
  obtain ⟨U,_,e⟩ := p
  apply Classical.byContradiction
  intro k
  let G := fun n r => stage U 0 n r ∨ ∃ i, i < n ∧ C i ∧ bit r i ≠ bit m i
  have t : ChoiceDef M G := by
    intro Γ A n r a l
    apply D.or (stageD (RV.const _) (Num.const _) a l)
    apply D.exN
    let i := Num.norm (V.last A)
    exact (i.lt a.up).and ((d i).and ((bitD l.up i).eq (bitD (RV.const _) i)).neg)
  have v (n) : Local n (G n) := by
    rintro r s z (u|⟨i,a,l,c⟩)
    · exact .inl (stageL _ _ _ _ _ z u)
    exact .inr ⟨i,a,l,fun b => c ((z i a).trans b)⟩
  have g (s n) (a : s ≤ n) (r) (u : G s r) : G n r :=
    u.imp (stage_mono a _) (fun ⟨i,b,l,c⟩ => ⟨i,tll b a,l,c⟩)
  have w (r) : ∃ n, G n r := by
    by_cases b : OpenAt U 0 r
    · obtain ⟨n,l⟩ := (covered ..).mp b
      exact ⟨n,.inl l⟩
    apply Classical.byContradiction
    exact fun z => k ⟨r,(e _).mpr b,fun i a =>
      not_not.mp fun u => z ⟨S i,.inr ⟨i,next _,a,u⟩⟩⟩
  obtain ⟨n,a⟩ := bounded_stage t v g w
  obtain ⟨r,b,c⟩ := h n
  rcases a r with l|⟨i,j,y,o⟩
  · exact (e _).mp b (stage_open _ l)
  exact o (c i j y)

namespace AddressOrder
variable (o : AddressOrder M)

theorem all_before (h : o.Through P i r) (l : j = i ∨ o.lt j i) : o.Through P j r := by
  rcases l with rfl|q
  · exact h
  refine ⟨h.1,fun k v => h.2 _ (.inr ?_)⟩
  exact v.elim (fun t => t.symm ▸ q) (fun t => o.trans t q)

theorem agree_through (u : o.Through P i r) (v : o.Through P i s)
    (j) (a : j = i ∨ o.lt j i) : bit r j = bit s j := by
  apply o.unique_cut (C:=fun k => k = i ∨ o.lt k i)
    (fun k => (k.eq (Num.const _)).or (o.defined k (Num.const _))) _ u.1 v.1 u.2 v.2 j a
  rintro k n (rfl|z) t
  · exact .inr t
  exact .inr (o.trans t z)

theorem cut_limit (p : EffectivelyClosed x P) (ne : ∃ r, P r)
    (d : InternalSet C) (closed : ∀ i j, C i → o.lt j i → C j)
    (h : ∀ j, C j → ∃ r, o.Through P j r) :
    ∃ m, P m ∧ ∀ j, C j → o.BestBit P j m := by
  let B := fun i => ∀ r, o.Through P i r → bit r i = 1
  have z : InternalSet B := by
    intro Γ A i a
    apply allR
    let r := RV.view (V.last A)
    exact (o.throughD (ec_region p) a.up r).imp ((bitD r a.up).eq (Num.const _))
  obtain ⟨b,e⟩ := internal_tape (p:=B) z
  have f (i r) (g : o.Through P i r) : bit r i = bit b i := by
    have a : bit r i = 1 ↔ bit b i = 1 :=
      ⟨fun q => (e _).mpr (fun _ l => (o.agree_through l g _ (.inl rfl)).trans q),
       fun q => (e _).mp q _ g⟩
    unfold bit
    rw [bit_one,bit_one] at a
    rw [propext a]
  have a (n) : ∃ r, P r ∧ ∀ i, i < n → C i → bit r i = bit b i := by
    rcases o.initial_max (C:=C) d n with u|⟨j,y,q⟩
    · obtain ⟨r,l⟩ := ne
      exact ⟨r,l,fun i t v => (u _ t v).elim⟩
    obtain ⟨r,g⟩ := h j y
    exact ⟨r,g.1,fun i t v => f i r (o.all_before g (q _ t v))⟩
  obtain ⟨m,l,t⟩ := agree_compact (C:=C) (m:=b) d p a
  refine ⟨m,l,?_⟩
  intro j y r g u q
  obtain ⟨s,w⟩ := h j y
  exact w.2 j (.inl rfl) r g
    (fun i v => (f i s (o.all_before w (.inr v))).trans
      ((t i (closed j i y v)).symm.trans (u i v)))
    ((f j s w).trans ((t j y).symm.trans q))

theorem through_all (p : EffectivelyClosed x P) (ne : ∃ r, P r) (i) :
    ∃ m, o.Through P i m := by
  let C := fun i => ¬∃ m, o.Through P i m
  have d : InternalSet C := by
    intro Γ A i a
    apply D.neg
    apply D.exR
    exact o.throughD (ec_region p) a.up (RV.view (V.last A))
  apply Classical.byContradiction
  intro k
  obtain ⟨j,a,g⟩ := o.first (C:=C) d ⟨i,k⟩
  obtain ⟨m,v,h⟩ := o.cut_limit (C:=fun n => o.lt n j) p ne
    (fun n => o.defined n (Num.const _)) (fun _ _ u t => o.trans t u)
    (fun n u => not_not.mp (g n u))
  apply a
  by_cases e : o.BestBit P j m
  · exact ⟨m,v,fun _ l => l.elim (fun b => b.symm ▸ e) (fun b => h _ b)⟩
  obtain ⟨s,z⟩ := not_forall.mp e
  have w : P s := not_not.mp fun q => z (fun t => (q t).elim)
  have u : o.Before j m s := not_not.mp fun q => z (fun _ t => (q t).elim)
  have b : bit s j ≠ 1 := fun t => z (fun _ _ _ => t)
  refine ⟨s,w,?_⟩
  rintro n (rfl|t) r y l q
  · exact (b q).elim
  exact h n t r y (fun i v => (u i (o.trans v t)).trans (l i v)) ((u n t).trans q)

/-- Successive compatible choices including every internal limit cut.
No external well-foundedness of a nonstandard model is used. -/
theorem compact_minimum (p : EffectivelyClosed x P) (ne : ∃ r, P r) :
    ∃ m, Least o.Lex P m := by
  obtain ⟨m,v,h⟩ := o.cut_limit (C:=fun _ => True) p ne
    (fun _ => (D.no _).neg.congr fun _ => ⟨fun _ => trivial,fun _ t => t⟩)
    (fun _ _ _ _ => trivial) (fun n _ => o.through_all p ne n)
  exact ⟨m,v,fun r a i => h i trivial r a⟩

end AddressOrder
end MartinLR.Recovery
