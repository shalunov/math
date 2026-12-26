import IU845Increasing
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}

theorem lawIn (Z : ZF M) (hw : Omega w) {P : M → Prop}
    (eq : ∀ i, i ∈ₘ D' ↔ P i)
    (law : IU844.FiniteLaw w X D' μ) (all' : At μ X t)
    (bnd : ∀ p, p ∈ₘ t → Frac w p) : FiniteLaw w μ P := by
  let β : Base M := ⟨Z,w,hw⟩
  have good {A a} (aa : At μ A a) : Good β a := by
    have ad := law.2.1.domain aa
    exact unitCut β (law.2.2.1 A a ad aa) (fun p pa =>
      bnd p (law.mono (sameZF Z) hw (law.1.2.1 A ad) aa all' p pa))
  have gg : Graph μ P (UnitCut w) := by
    refine ⟨?_,fun i h => law.2.1.2 _ ((eq _).mpr h)⟩
    intro p hp
    obtain ⟨A,a,ad,e⟩ := law.2.1.1 p hp
    exact ⟨A,a,(eq _).mp ad,good (A := A) (a := a) ⟨p,hp,e⟩,e⟩
  have add' {A B S a b u} (d : Disjoint A B) (un : Union A B S)
      (aa : At μ A a) (bb : At μ B b) (su : At μ S u) : CutSum w a b u :=
    fromSum (good aa) (good bb) (good su)
      (law.2.2.2.2.1 A B S a b u (law.2.1.domain aa) (law.2.1.domain bb) d un aa bb su)
  refine ⟨gg,law.2.2.2.1,fun _ _ _ _ _ _ => add',?_⟩
  intro f hf dec vanish p fp pos
  obtain ⟨l,cp⟩ := codeFrac β fp
  obtain ⟨g,hg,d⟩ := diffs Z hw eq law.1 ((eq X).mp law.1.1) hf
  have inc : IU844.Increasing w g := by
    intro i j A B ij jw ia jb x xa
    obtain ⟨S,is'⟩ := hf.get (hg.pair ia).1
    obtain ⟨T,jt⟩ := hf.get jw
    obtain ⟨xx,xs⟩ := (d _ _ _ is' ia x).mp xa
    exact (d _ _ _ jt jb x).mpr ⟨xx,fun xt => xs (dec i j S T ij is' jt x xt)⟩
  have un : IU844.SeqUnion w g X := by
    intro x
    constructor
    · intro xx
      obtain ⟨i,T,it,xt⟩ := vanish x
      obtain ⟨A,ia⟩ := hg.get (hf.pair it).1
      exact ⟨i,A,(hf.pair it).1,ia,(d _ _ _ it ia x).mpr ⟨xx,xt⟩⟩
    · rintro ⟨i,A,iw,ia,xa⟩
      exact law.1.2.1 A ((eq _).mpr (hg.pair ia).2) x xa
  have cont := law.2.2.2.2.2 g X t (asMaps eq hg) inc un all'
  by_cases et : EmptySet t
  · obtain ⟨i,_,iw⟩ := hw.1.1
    obtain ⟨B,ib⟩ := hf.get iw
    obtain ⟨b,bb⟩ := gg.get (hf.pair ib).2
    exact ⟨i,B,b,ib,bb,fun pb => et p (law.mono (sameZF Z) hw
      (law.1.2.1 B (law.2.1.domain bb)) bb all' p pb)⟩
  obtain ⟨x,y,⟨r,rt,cr⟩,ny,yx⟩ := (good all').grid et (cp.positive.mp pos)
  obtain ⟨i,A,a,iw,ia,aa,ra⟩ := (cont r).mp rt
  obtain ⟨B,ib⟩ := hf.get iw
  obtain ⟨b,bb⟩ := gg.get (hf.pair ib).2
  have di := d i B A ib ia
  have dis : Disjoint A B := fun k ka kb => ((di k).mp ka).2 kb
  have u : Union A B X := by
    intro k
    rw [di k]
    exact ⟨fun kx => (Classical.em (k ∈ₘ B)).symm.imp_left (fun h => ⟨kx,h⟩),
      fun h => h.elim And.left (law.1.2.1 B (law.2.1.domain bb) k)⟩
  refine ⟨i,B,b,ib,bb,fun pb => ?_⟩
  have sum := (add' dis u aa bb all').sumAt (good aa) (good bb)
    (fun e => e r ra) (fun e => e p pb)
  exact ny ((sum y).mpr ⟨x,l,⟨r,ra,cr⟩,⟨p,pb,cp⟩,yx⟩)
end IU845.Join
