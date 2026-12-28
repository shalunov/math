import NativeLayout1634

/-! A single system of ground injections for countable subsets of
each possible outer intersection. Equal outer intersections use exactly
the same injection. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}

open IU16410.Construct (collect_df collect_iff)

def SmallParts (V : ZFCModel.{0}) (Z Y : V.obj) :=
  ∀ s, V.mem s Y ↔ V.sub s Z ∧ V.AtMost s V.omega

def Coding (V : ZFCModel.{0}) (Z f : V.obj) :=
  ∃ Y, SmallParts V Z Y ∧ V.Map f Y (V.power V.omega) ∧
    ∀ s t, V.mem s Y → V.mem t Y → V.ev f s = V.ev f t → s = t

def Family (V : ZFCModel.{0}) (F : V.obj) :=
  ∀ Z, V.sub Z V.omegaTwo → V.AtMost Z V.omegaOne → Coding V Z (V.ev F Z)

theorem pair_codes (v : Scale V) : ∃ F, Family V F := by
  obtain ⟨S,u,_⟩ := small_universe (inf_one V) (inf_two V) v.second (V.refl_bound _)
  obtain ⟨W,w⟩ := V.cartesian (V.power V.omegaTwo) (V.power V.omega)
  obtain ⟨R,r⟩ := V.defineRel S (V.power W) (Coding V) (by
    unfold Coding SmallParts
    apply DP.some
    apply DP.both
    · apply DP.every
      apply DP.iff
      · slots1634
      exact (DP.sub (DF.here _) (DF.here _).up.up.up).both (DP.bound (DF.here _) (DF.const _ _))
    exact (DP.graph (DF.here _).up (DF.here _) (DF.const _ _)).both
      (DP.inj (DF.here _).up (DF.here _)))
  obtain ⟨F,m,g⟩ := select r (by
    intro Z hz
    obtain ⟨a,b⟩ := (u _).mp hz
    obtain ⟨Y,j,k⟩ := small_universe ⟨V.omega_card,.inl rfl⟩ (inf_one V) v.first b
    obtain ⟨f,fm,l⟩ := IU16410.ZFCModel.trans k (sym_bound v.first)
    refine ⟨f,(V.laws.power_spec _ _).mpr ?_,Y,j,fm,fun _ _ h e => ev_inj fm l h e⟩
    intro t ht
    obtain ⟨s,hs,rfl⟩ := fm.1 _ ht
    have z : V.sub s V.omegaTwo := fun _ h => a _ (((j _).mp hs).1 _ h)
    exact (w _).mpr ⟨s,_,(V.laws.power_spec _ _).mpr z,(fm.2 _ hs).1,rfl⟩)
  refine ⟨F,?_⟩
  intro Z s t
  have h := (u _).mpr ⟨s,t⟩
  rw [ev_map m h]
  exact g _ h

def meetRow (V : ZFCModel.{0}) (r i j : V.obj) :=
  IU16410.Construct.collect V (fun t => V.mem t V.omegaTwo ∧ V.atPair r i t ∧ V.atPair r j t)

theorem meetRow_iff (V : ZFCModel.{0}) (r i j t : V.obj) :
    V.mem t (meetRow V r i j) ↔ V.mem t V.omegaTwo ∧ V.atPair r i t ∧ V.atPair r j t :=
  IU16410.Construct.collect_iff (V.defineSet V.omegaTwo
    (fun t => V.atPair r i t ∧ V.atPair r j t) (by slots1634)) t

theorem meetRowDF {Z : Type} {C : V.Ctx Z} {r i j : Z → V.obj}
    (f : DF C r) (g : DF C i) (h : DF C j) :
    DF C (fun z => meetRow V (r z) (i z) (j z)) :=
  IU16410.Construct.collect_df
    (fun z x => V.mem x V.omegaTwo ∧ V.atPair (r z) (i z) x ∧ V.atPair (r z) (j z) x)
    ((DP.mem (DF.here _) (DF.const _ V.omegaTwo)).both
      ((DP.atPair f.up g.up (DF.here _)).both (DP.atPair f.up h.up (DF.here _))))
    (fun _ => ⟨_,meetRow_iff _ _ _ _⟩)

abbrev united (V : ZFCModel.{0}) (p i j : V.obj) := meetRow V (allPts V p) i j
abbrev chosen (V : ZFCModel.{0}) (p i j : V.obj) := meetRow V (pts V p) i j

theorem meet_code {F : V.obj} (a : Family V F) (u : D.plain.valid p) (i j : V.obj) :
    ∃ Y, SmallParts V (united V p i j) Y ∧
      V.Map (V.ev F (united V p i j)) Y (V.power V.omega) ∧
      (∀ s t, V.mem s Y → V.mem t Y →
        V.ev (V.ev F (united V p i j)) s = V.ev (V.ev F (united V p i j)) t → s = t) ∧
      V.mem (chosen V p i j) Y := by
  have b := pieces u
  have l := row_data (inf_one V) V.laws.omegaTwo_spec b.outer
  have n := row_data ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec b.inner
  have sz := fibre_size (S:=united V p i j) (i:=i) l.size
    (fun _ h => ((meetRow_iff _ _ _ _ _).mp h).2.1)
  obtain ⟨Y,y,m,r⟩ := a _ (fun _ h => ((meetRow_iff _ _ _ _ _).mp h).1) sz
  refine ⟨Y,y,m,r,(y _).mpr ⟨?_,fibre_size (i:=i) n.size
    (fun _ h => ((meetRow_iff _ _ _ _ _).mp h).2.1)⟩⟩
  intro t ht
  obtain ⟨g,k,e⟩ := (meetRow_iff _ _ _ _ _).mp ht
  exact (meetRow_iff _ _ _ _ _).mpr ⟨g,b.incl _ k,b.incl _ e⟩

end Lock
end
end IU1634.Native
