import IUPrintedTheorem453Stock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
namespace DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

/-- Normal forms for a stack of equally long ordinal blocks. -/
theorem block_end {l n : Ordinal.{u}} {r : Ordinal.{u}} (hr : r<l) :
    l*n+r<l*(n+1) := by
  rw [mul_add,mul_one]
  exact add_lt_add_right hr _

theorem block_lt_of_index {l n n' r r' : Ordinal.{u}} (hl : 0<l)
    (hn : n<n') (hr : r<l) : l*n+r<l*n'+r' := by
  have h : n+1≤n' := succ_le_iff.mpr hn
  exact (block_end hr).trans_le
    ((mul_le_mul_of_nonneg_left h hl.le).trans le_self_add)

theorem block_lt_iff {l n n' r r' : Ordinal.{u}} (hl : 0<l) (hr : r<l) (hr' : r'<l) :
    l*n+r<l*n'+r' ↔ n<n' ∨ n=n' ∧ r<r' := by
  constructor
  · intro h
    rcases lt_trichotomy n n' with hlt|he|hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨he,(by simpa only [he,add_lt_add_iff_left] using h)⟩
    · exact (h.not_gt (block_lt_of_index hl hgt hr')).elim
  · rintro (hn | ⟨rfl,hr⟩)
    · exact block_lt_of_index hl hn hr
    · exact add_lt_add_right hr _

def blockQuotient {l : Ordinal.{u}} (hl : 0<l) (x : Rank (l*ω)) : ℕ :=
  Classical.choose (Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt hl.ne').mp x.2))

theorem blockQuotient_cast {l : Ordinal.{u}} (hl : 0<l) (x : Rank (l*ω)) :
    x.1/l=(blockQuotient hl x : Ordinal.{u}) :=
  Classical.choose_spec (Ordinal.lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt hl.ne').mp x.2))

def blockRemainder {l : Ordinal.{u}} (hl : 0<l) (x : Rank (l*ω)) : Rank l :=
  ⟨x.1%l,Ordinal.mod_lt _ hl.ne'⟩

theorem block_decompose {l : Ordinal.{u}} (hl : 0<l) (x : Rank (l*ω)) :
    l*(blockQuotient hl x : Ordinal.{u})+(blockRemainder hl x).1=x.1 := by
  change l*(blockQuotient hl x : Ordinal.{u})+x.1%l=x.1
  rw [←blockQuotient_cast hl x,Ordinal.div_add_mod]

def blockAt {l : Ordinal.{u}} (hl : 0<l) (n : ℕ) (r : Rank l) : Rank (l*ω) :=
  ⟨l*(n : Ordinal.{u})+r.1,(block_end r.2).trans_le
    (mul_le_mul_of_nonneg_left (by
      rw [←Nat.cast_add_one]
      exact (Ordinal.natCast_lt_omega0 (n+1)).le) hl.le)⟩

/-- A finite coloring of a power of omega has a full-sized monochromatic
suborder. Induction on the exponent proves the printed partition use
directly, without an unverified natural-sum cardinal inequality. -/
theorem omega_power_partition (e : Ordinal.{u}) {C : Type v} [Finite C]
    : ∀ f : Rank ((ω : Ordinal.{u})^e)→C,
      ∃ c,Nonempty (Rank ((ω : Ordinal.{u})^e) ↪o {r // f r=c}) := by
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    rcases Ordinal.zero_or_succ_or_isSuccLimit e with e0|⟨d,rfl⟩|hLim
    · subst e
      rw [Ordinal.opow_zero]
      intro f
      let z : Rank (1 : Ordinal.{u}) := ⟨0,show (0 : Ordinal.{u})<1 from zero_lt_one⟩
      have h (x : Rank (1 : Ordinal.{u})) : x=z := by
        have hx : x.1<(1 : Ordinal.{u}) := x.2
        have hx' : x.1≤0 := Order.lt_succ_iff.mp (by simpa only [Order.succ_eq_add_one,zero_add] using hx)
        exact Subtype.ext (hx'.antisymm zero_le)
      refine ⟨f z,⟨OrderEmbedding.ofStrictMono (fun x=>⟨x,congrArg f (h x)⟩) ?_⟩⟩
      intro x y hxy
      exact False.elim ((lt_irrefl z) (by simpa only [h x,h y] using hxy))
    · rw [Order.succ_eq_add_one,Ordinal.opow_add_one]
      intro f
      let l : Ordinal.{u} := (ω : Ordinal.{u})^d
      let hl : 0<l := opow_pos _ omega0_pos
      let base (n : ℕ) := blockAt hl n
      have hh (n : ℕ) := ih d (Order.lt_succ d) (f ∘ base n)
      choose key hKey using hh
      let pick (n : ℕ) := Classical.choice (hKey n)
      let A (c : C) := {n | key n=c}
      have hInf : ∃ c,(A c).Infinite := by
        by_contra! hn
        have E : (⋃ c,A c)=univ := by ext n; simp [A]
        have hf := Set.finite_iUnion hn
        rw [E] at hf
        exact Set.infinite_univ hf
      obtain ⟨c,hc⟩ := hInf
      let _ : Infinite (A c) := hc.to_subtype
      obtain ⟨seq,hSeq | hSeq⟩ := Infinite.exists_strictMono_or_strictAnti (A c)
      · let dest (x : Rank (l*ω)) : {r // f r=c} := by
          let t := seq (blockQuotient hl x)
          let z := pick t.1 (blockRemainder hl x)
          exact ⟨base t.1 z.1,z.2.trans t.2⟩
        refine ⟨c,⟨OrderEmbedding.ofStrictMono dest ?_⟩⟩
        intro x y hxy
        have h : l*(blockQuotient hl x : Ordinal.{u})+(blockRemainder hl x).1 <
            l*(blockQuotient hl y : Ordinal.{u})+(blockRemainder hl y).1 := by
          rw [block_decompose,block_decompose]
          exact hxy
        rcases (block_lt_iff hl (blockRemainder hl x).2 (blockRemainder hl y).2).1 h with
          hn|⟨he,hr⟩
        · have hS := hSeq (Nat.cast_lt.mp hn)
          exact block_lt_of_index hl (Nat.cast_lt.mpr hS) (pick _ _).1.2
        · have he' : blockQuotient hl x=blockQuotient hl y := Nat.cast_inj.mp he
          change l*((seq (blockQuotient hl x)).1 : Ordinal.{u})+
              (pick (seq (blockQuotient hl x)).1 (blockRemainder hl x)).1.1 <
            l*((seq (blockQuotient hl y)).1 : Ordinal.{u})+
              (pick (seq (blockQuotient hl y)).1 (blockRemainder hl y)).1.1
          rw [he']
          have hK : (pick (seq (blockQuotient hl y)).1 (blockRemainder hl x)).1.1 <
              (pick (seq (blockQuotient hl y)).1 (blockRemainder hl y)).1.1 := (pick _).strictMono hr
          exact add_lt_add_right hK _
      · exact (not_strictAnti_of_wellFoundedLT seq hSeq).elim
    · intro f
      let fiber (c : C) := {r : Rank ((ω : Ordinal.{u})^e) | f r=c}
      let ord (c : C) := typeLT (fiber c)
      let l : Ordinal.{u} := ω^e
      have live : 0<l := opow_pos _ omega0_pos
      let _ : Nonempty C := ⟨f ⟨0,live⟩⟩
      by_contra! h
      have hSmall (c : C) : ord c < Ordinal.lift.{u+1} l := by
        by_contra! H
        rw [←Ordinal.type_lt_Iio] at H
        obtain ⟨g⟩ := Ordinal.type_le_iff'.mp H
        have HH := h c
        change IsEmpty (Rank l ↪o fiber c) at HH
        exact HH.false (OrderEmbedding.ofStrictMono g (fun _ _ h=>g.map_rel_iff.mpr h))
      have hDom (c : C) : ∃ d<e,ord c<Ordinal.lift.{u+1} ((ω : Ordinal.{u})^d) := by
        obtain ⟨z,hz,eq⟩ := Ordinal.lt_lift_iff.mp (hSmall c)
        have hS : ∃ d<e,z<(ω : Ordinal.{u})^d := by
          by_contra! H
          exact hz.not_ge ((Ordinal.opow_le_of_isSuccLimit omega0_ne_zero hLim).mpr H)
        obtain ⟨d,hd,hd'⟩ := hS
        exact ⟨d,hd,eq ▸ Ordinal.lift_lt.mpr hd'⟩
      choose bound hb hbd using hDom
      obtain ⟨c₀,hMax⟩ := Finite.exists_max bound
      let d := bound c₀
      let inc (r : Rank ((ω : Ordinal.{u})^d)) : Rank l :=
        ⟨r.1,r.2.trans ((Ordinal.opow_lt_opow_iff_right one_lt_omega0).mpr (hb c₀))⟩
      obtain ⟨c,⟨g⟩⟩ := ih d (hb c₀) (f ∘ inc)
      let g' (r : Rank ((ω : Ordinal.{u})^d)) : fiber c := ⟨inc (g r).1,(g r).2⟩
      have ig : StrictMono g' := fun _ _ h=>g.strictMono h
      have hOpp : Ordinal.lift.{u+1} ((ω : Ordinal.{u})^d)≤ord c := by
        rw [←Ordinal.type_lt_Iio]
        exact Ordinal.type_le_iff'.mpr ⟨RelEmbedding.ofMonotone g' ig⟩
      have hLe : Ordinal.lift.{u+1} ((ω : Ordinal.{u})^(bound c))≤Ordinal.lift.{u+1} ((ω : Ordinal.{u})^d) :=
        Ordinal.lift_le.mpr ((Ordinal.opow_le_opow_iff_right one_lt_omega0).mpr (hMax c))
      exact (hbd c).not_ge (hLe.trans hOpp)

end
end DegreeOrdinal
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.omega_power_partition
