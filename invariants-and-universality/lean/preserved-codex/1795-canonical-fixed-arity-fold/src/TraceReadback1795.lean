import SuffixWitness1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Canonical
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {n P ord h j s a t k i l b w v u : S.{u}} {keys : List S.{u}}

theorem slotCongr {l' : S.{u}} (e : l.Equiv l')
    (r : H.atSlot C h j s a t l k u) : H.atSlot C h j s a t l' k u := by
  obtain ⟨b,hb,p,q⟩ := r
  exact ⟨b,hb,(PSet.Mem.congr_left (pairSet_congr e (.refl _))).mp p,q⟩

/-- Read only actual edges of v. There is no selection of a sequence
of representatives in the reverse direction. -/
theorem readSuffix {offset : ℕ} (fn : SetFunction b H.pool v)
    (start : pairSet (N.tick offset) u ∈ v)
    (terminal : ∃ e ∈ H.pool, pairSet (N.tick (offset + keys.length)) e ∈ v ∧ H.one h e)
    (step : ∀ i (hi : i < keys.length), ∃ x ∈ H.pool, H.atSlot C h j s a t keys[i] k x ∧
      ProductAt H h v (N.tick (offset+i)) (N.tick (offset+i+1)) x) :
    H.word C h j s a t k keys u := by
  induction keys generalizing offset u with
  | nil =>
    obtain ⟨e,_,edge,unit⟩ := terminal
    exact (PSet.Mem.congr_left (pairSet_congr (.refl h) (unique fn start edge))).mpr unit
  | cons l ls ih =>
    obtain ⟨x,hx,slot,z,_,ez,y,hy,ey,mul⟩ := step 0 (Nat.succ_pos _)
    refine ⟨x,hx,slot,y,hy,ih (offset := offset+1) ey ?_ ?_,?_⟩
    · simpa only [List.length_cons,Nat.add_succ,Nat.succ_add] using terminal
    · intro i hi
      simpa only [Nat.add_succ,Nat.succ_add,List.getElem_cons_succ] using
        step (i+1) (Nat.succ_lt_succ hi)
    exact (PSet.Mem.congr_left (pairSet_congr (.refl (pairSet h x))
      (pairSet_congr (.refl y) (unique fn start ez)))).mpr mul

theorem wordOfTrace (q : Positions V N n P ord keys)
    (r : RawWordTrace H C N n P ord h j s a t k u) :
    u ∈ H.pool ∧ H.word C h j s a t k keys u := by
  obtain ⟨v,_,_,_,⟨b,_,_,fn⟩,root,⟨e,he,en,one⟩,all⟩ := r
  refine ⟨(typed fn root).2,readSuffix (offset := 0) fn root ?_ ?_⟩
  · rw [Nat.zero_add]
    exact ⟨_,he,(PSet.Mem.congr_left (pairSet_congr q.size (.refl _))).mp en,one⟩
  intro i hi
  rw [Nat.zero_add]
  have edge := q.reads _ hi
  obtain ⟨b,hb,succ,l,_,el,x,hx,z,y,hy,ey,w,hw,ew,mul⟩ := all _ (typed q.order.1.1 edge).1
  have nextEq := N.succEq (.refl (N.tick i)) hb succ
  exact ⟨_,hx,slotCongr (unique q.order.1.1 el edge) z,y,hy,ey,w,hw,
    (PSet.Mem.congr_left (pairSet_congr nextEq (.refl _))).mp ew,mul⟩

theorem traceIff (c : Frame V m) (down : ∀ n ∈ O, Normalize.sub n O)
    (q : Positions V N n P ord keys) :
    RawWordTrace H C N n P ord h j s a t k u ↔
      u ∈ H.pool ∧ H.word C h j s a t k keys u :=
  ⟨wordOfTrace q,fun r => traceOfWord c down q r.1 r.2⟩

theorem traceZero (c : Frame V m) (down : ∀ n ∈ O, Normalize.sub n O)
    (q : Positions V N n P ord []) :
    RawWordTrace H C N n P ord h j s a t k u ↔ u ∈ H.pool ∧ H.one h u :=
  traceIff c down q

end IU1795.Ordinary.Canonical
end
