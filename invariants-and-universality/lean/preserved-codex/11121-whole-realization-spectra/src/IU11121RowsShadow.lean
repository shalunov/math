import IU11121RowsExtreme
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def Shadow (V : ZFCModel.{0}) (L a e : V.obj) :=
  ∀ x y, V.atPair L x y → (V.mem x a ↔ V.mem y e)

def FullRelation (V : ZFCModel.{0}) (L i S c ν : V.obj) :=
  (∀ x y, V.atPair L x y → V.mem x i ∧ V.mem y S) ∧
    ∀ e, V.mem e c → (∀ x y, V.atPair L x y → ¬ V.mem y e) → V.app ν e = V.empty

theorem shadow_diff (aA : Shadow V L a A) (eE : Shadow V L e E)
    (dif : Diff V.toSets a e t) (dif' : Diff V.toSets A E T) : Shadow V L t T := by
  intro x y h
  rw [dif,dif',aA _ _ h,eE _ _ h]

theorem shadow_union (mf : V.Map f V.omega b)
    (ev : ∀ a, V.mem a b → Shadow V L a (V.app h a))
    (read : ∀ n, V.mem n V.omega → V.app g n = V.app h (V.app f n))
    (un : UnionSeq V.toSets f a) (un' : UnionSeq V.toSets g A) : Shadow V L a A := by
  intro x y xy
  rw [un,un']
  refine exists_congr fun n => and_congr_right fun mn => ?_
  rw [read _ mn]
  exact ev _ (mf.2 _ mn).1 _ _ xy

theorem choose_shadows (s : ∀ a, V.mem a b → ∃ e, V.mem e c ∧ Shadow V L a e) :
    ∃ h, V.Map h b c ∧ ∀ a, V.mem a b → Shadow V L a (V.app h a) := by
  obtain ⟨R,hR⟩ := V.relate b c (V.env L) (fun z => Shadow V (z 2) (z 0) (z 1))
    (by unfold Shadow;int16410)
  exact select hR s

theorem shadow_generated {P : V.obj → Prop} (gen : Generated V.toSets i b P)
    (sig : Sigma V.toSets S c) (full : FullRelation V L i S c ν)
    (init : ∀ a, P a → ∃ e, V.mem e c ∧ Shadow V L a e) :
    ∃ h, V.Map h b c ∧ ∀ a, V.mem a b → Shadow V L a (V.app h a) := by
  obtain ⟨D,hD⟩ := V.cut b (push c (V.env L))
    (fun s => ∃ e, V.mem e (s 1) ∧ Shadow V (s 2) (s 0) e) (by unfold Shadow;int16410)
  change ∀ a, V.mem a D ↔ V.mem a b ∧ ∃ e, V.mem e c ∧ Shadow V L a e at hD
  have sub : V.sub D b := fun _ m => ((hD _).mp m).1
  have sd : Sigma V.toSets i D := by
    refine ⟨fun _ m => gen.1.1 _ (sub _ m),(hD _).mpr ⟨gen.1.2.1,S,sig.2.1,fun x y xy =>
      iff_of_true (full.1 _ _ xy).1 (full.1 _ _ xy).2⟩,?_,?_⟩
    · intro a e t ma me dif
      obtain ⟨mb,A,mA,hA⟩ := (hD _).mp ma
      obtain ⟨eb,E,mE,hE⟩ := (hD _).mp me
      obtain ⟨T,dT⟩ := difference V.laws A E
      exact (hD _).mpr ⟨gen.1.2.2.1 _ _ _ mb eb dif,_,sig.2.2.1 _ _ _ mA mE dT,
        shadow_diff hA hE dif dT⟩
    intro f a mf un
    obtain ⟨h,mh,ev⟩ := choose_shadows (fun _ m => ((hD _).mp m).2)
    obtain ⟨g,mg,read⟩ := IU11122.compose_internal mf mh
    obtain ⟨A,mA,un'⟩ := union_event sig mg
    exact (hD _).mpr ⟨gen.1.2.2.2 _ _ (codomain mf sub) un,_,mA,
      shadow_union mf ev read un un'⟩
  have cover := gen.2.2 _ sd (fun _ m => (hD _).mpr ⟨gen.2.1 _ m,init _ m⟩)
  exact choose_shadows (fun _ m => ((hD _).mp (cover _ m)).2)

theorem shadow_le (p : Probability V.toSets S c ν) (full : FullRelation V L i S c ν)
    (ma : V.mem a c) (me : V.mem e c)
    (le : ∀ x y, V.atPair L x y → V.mem y a → V.mem y e) :
    V.sub (V.app ν a) (V.app ν e) := by
  obtain ⟨t,dt⟩ := difference V.laws a e
  have mt := p.1.2.2.1 _ _ _ ma me dt
  have zt := full.2 _ mt fun x y xy m => ((dt _).mp m).2 (le _ _ xy ((dt _).mp m).1)
  exact IU11122.measure_le_off_patch p ma me mt zt fun _ _ no hit =>
    Classical.byContradiction fun bad => no ((dt _).mpr ⟨hit,bad⟩)

theorem shadow_eq (p : Probability V.toSets S c ν) (full : FullRelation V L i S c ν)
    (ma : V.mem a c) (me : V.mem e c)
    (eq : ∀ x y, V.atPair L x y → (V.mem y a ↔ V.mem y e)) :
    V.app ν a = V.app ν e :=
  sub_eq (V := V) (shadow_le p full ma me fun x y h => (eq x y h).mp)
    (shadow_le p full me ma fun x y h => (eq x y h).mpr)

end
end IU11121.Spectra.FreshRows
