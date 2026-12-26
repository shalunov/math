import IU845SumLink
import IU844Price
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}


theorem asGraph {P : M → Prop} (eq : ∀ i, i ∈ₘ D' ↔ P i)
    (hf : IU844.Maps f w D') : Graph f (fun i => i ∈ₘ w) P := by
  refine ⟨?_,hf.1.2⟩
  intro p pf
  obtain ⟨x,y,hx,op⟩ := hf.1.1 p pf
  exact ⟨x,y,hx,(eq y).mp (hf.2 _ _ hx ⟨p,pf,op⟩),op⟩

theorem asMaps {P : M → Prop} (eq : ∀ i, i ∈ₘ D' ↔ P i)
    (hf : Graph f (fun i => i ∈ₘ w) P) : IU844.Maps f w D' :=
  ⟨graph hf (fun _ => Iff.rfl),fun _ _ _ e => (eq _).mpr (hf.pair e).2⟩

theorem diffs (Z : ZF M) (hw : Omega w) {P : M → Prop}
    (eq : ∀ i, i ∈ₘ D' ↔ P i) (sig : IU844.SigmaAlgebra w X D')
    (ha : P A) (hf : Graph f (fun i => i ∈ₘ w) P) :
    ∃ g, Graph g (fun i => i ∈ₘ w) P ∧ ∀ i B T, At f i B → At g i T → Diff A B T := by
  let R (i x : M) := x ∈ₘ A ∧ ¬ ∃ B, At f i B ∧ x ∈ₘ B
  have d : D (fun v : Fin 2 → M => R (v 0) (v 1)) := by unfold R; by_formula
  have iff' (i B : M) (ib : At f i B) (x : M) : R i x ↔ x ∈ₘ A ∧ ¬ x ∈ₘ B := by
    exact and_congr_right fun _ => not_congr ⟨fun ⟨T,it,xt⟩ => hf.uniq it ib ▸ xt,
      fun xb => ⟨B,ib,xb⟩⟩
  obtain ⟨g,gg,e⟩ := Z.setSequence w R P d (by
    intro i iw
    obtain ⟨B,ib⟩ := hf.get iw
    obtain ⟨T,dt,td⟩ := sig.diff (sameZF Z) hw ((eq A).mpr ha) ((eq B).mpr (hf.pair ib).2)
    exact ⟨T,(eq T).mp td,fun x => (dt x).trans (iff' i B ib x).symm⟩)
  exact ⟨g,gg,fun i B T ib it x => (e i T it x).trans (iff' i B ib x)⟩

theorem diffSplit {P : M → Prop} (law : FiniteLaw w μ P) (ab : Sub B A)
    (dt : Diff A B X) (aa : At μ A a) (bb : At μ B b) (xx : At μ X x) :
    CutSum w b x a := by
  refine law.2.2.1 B X A b x a (fun i ib ix => ((dt i).mp ix).2 ib) ?_ bb xx aa
  intro i
  rw [dt]
  exact ⟨fun ia => (Classical.em (i ∈ₘ B)).imp_right (fun n => ⟨ia,n⟩),
    fun h => h.elim (ab i) And.left⟩

theorem lawOut (Z : ZF M) (hw : Omega w) {P : M → Prop}
    (eq : ∀ i, i ∈ₘ D' ↔ P i) (sig : IU844.SigmaAlgebra w X D')
    (law : FiniteLaw w μ P) : IU844.FiniteLaw w X D' μ := by
  let β : Base M := ⟨Z,w,hw⟩
  have good {A a} (aa : At μ A a) : Good β a := (law.1.pair aa).2
  refine ⟨sig,graph law.1 eq,fun _ _ _ e => finiteReal (good e),law.2.1,?_,?_⟩
  · intro A B T a b t _ _ d un aa bb tt
    exact toSum (good aa) (good bb) (good tt) (law.2.2.1 _ _ _ _ _ _ d un aa bb tt)
  intro f A a mf inc un aa p
  have gf := asGraph eq mf
  have sub (i B : M) (ib : At f i B) : Sub B A :=
    fun x xb => (un x).mpr ⟨i,B,(gf.pair ib).1,ib,xb⟩
  obtain ⟨g,gg,e⟩ := diffs Z hw eq sig (law.1.pair aa).1 gf
  constructor
  · intro pa
    obtain ⟨l,cp⟩ := codeFrac β ((good aa).1 _ pa)
    obtain ⟨r,fr,pos,out⟩ := (good aa).margin (x := l) ⟨p,pa,cp⟩
    have dec : Decreasing g := by
      intro i j S T ij is' jt x xt
      obtain ⟨B,ib⟩ := gf.get (gg.pair is').1
      obtain ⟨U,ju⟩ := gf.get (gg.pair jt).1
      obtain ⟨xa,xu⟩ := (e j U T ju jt x).mp xt
      exact (e i B S ib is' x).mpr ⟨xa,fun xb =>
        xu (inc i j B U ij (gg.pair jt).1 ib ju x xb)⟩
    have vanish : Vanishes g := by
      intro x
      by_cases xa : x ∈ₘ A
      · obtain ⟨i,B,iw,ib,xb⟩ := (un x).mp xa
        obtain ⟨T,it⟩ := gg.get iw
        exact ⟨i,T,it,fun xt => ((e i B T ib it x).mp xt).2 xb⟩
      obtain ⟨i,_,iw⟩ := hw.1.1
      obtain ⟨T,it⟩ := gg.get iw
      obtain ⟨B,ib⟩ := gf.get iw
      exact ⟨i,T,it,fun xt => xa ((e i B T ib it x).mp xt).1⟩
    obtain ⟨i,T,t,it,tt,nr⟩ := law.2.2.2 g gg dec vanish r fr pos
    obtain ⟨B,ib⟩ := gf.get (gg.pair it).1
    obtain ⟨b,bb⟩ := law.1.get (gf.pair ib).2
    have sum := diffSplit law (sub i B ib) (e _ _ _ ib it) aa bb tt
    exact ⟨i,B,b,(gf.pair ib).1,ib,bb,((good bb).iff cp).mpr (out b t (good bb) (good tt) sum nr)⟩
  · rintro ⟨i,B,b,iw,ib,bb,pb⟩
    obtain ⟨T,it⟩ := gg.get iw
    obtain ⟨t,tt⟩ := law.1.get (gg.pair it).2
    exact (diffSplit law (sub i B ib) (e _ _ _ ib it) aa bb tt).subs.1 p pb

end IU845.Join
