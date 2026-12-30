import IU13BMountPairSeeds
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

variable {f : M.obj}

def ClipAt (M : ZFCModel.{0}) : Test M := fun X p i y =>
  ∃ f, M.mem f X ∧ ∃ I, M.mem I X ∧ OrderedIn M X p f I ∧
    ∃ z, M.mem z X ∧ graphIn M X f i z ∧
      ∀ a, M.mem a X → (M.mem a y ↔ M.mem a I ∧ M.mem a z)

theorem clip_adm (M : ZFCModel.{0}) : AdmittedTest M (ClipAt M) := by
  have p := ordered_test M 2 0 1 (by decide) (by decide) (by decide)
  have r := graphIn_adm M 0 4 3 (by decide) (by decide) (by decide)
  have m := ((member M 6 5).iff ((member M 6 1).and (member M 6 3))).all 6
  exact ((p.and ((r.and m).some 3)).some 1).some 0

theorem Local.clip (h : Local M Q) (dq : M.mem D Q) (iq : M.mem I Q)
    (fq : M.mem f Q) (mf : M.Map f D Q) :
    ∃ g, M.mem g Q ∧ M.Map g D Q ∧ ∀ i, M.mem i D → meet M I (M.app f i) (M.app g i) := by
  have pair := h.ordered fq iq
  obtain ⟨U,uq,p⟩ := h.internal_power iq
  obtain ⟨g,gq,m,v⟩ := h.choice _ (clip_adm M) _ dq _ uq _ pair (by
    intro i hi
    have j := mf.2 _ hi
    obtain ⟨y,yq,w⟩ := h.sep iq j.1 (fun _ a t => M.mem t a) (member M 4 2)
    exact ⟨_,(p _).mpr ⟨yq,fun _ a => ((w _).mp a).1⟩,_,fq,_,iq,
      (ordered_in_iff h.trans pair fq iq).mpr rfl,_,j.1,
      (graphIn_iff h.trans fq (h.trans _ dq _ hi) j.1).mpr j.2,fun a _ => w a⟩)
  have q i (hi : M.mem i D) := h.trans _ uq _ (m.2 _ hi).1
  refine ⟨_,gq,⟨m.1,fun _ i => ⟨q _ i,(m.2 _ i).2⟩⟩,?_⟩
  intro i hi a
  obtain ⟨_,x,_,y,b,z,zq,e,t⟩ := v _ hi
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff h.trans pair x y).mp b)
  rw [map_at mf ((graphIn_iff h.trans fq (h.trans _ dq _ hi) zq).mp e)]
  exact ⟨fun h' => (t _ (h.trans _ (q _ hi) _ h')).mp h',
    fun h' => (t _ (h.trans _ iq _ h'.1)).mpr h'⟩
end IU13B1.Neeman
