import IU13BMountAfter
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}

def Indicator (M : ZFCModel.{0}) (q : M.obj → M.obj → M.obj → Prop) : Test M :=
  fun X p i y => (q X p i ↔ ¬∃ a, M.mem a X ∧ M.mem a y)

theorem Local.sep (h : Local M X) (dx : M.mem D X) (ax : M.mem A X)
    (w : M.obj → M.obj → M.obj → Prop)
    (adm : Adm M (fun Z v => w Z (v 2) (v 4))) :
    ∃ U, M.mem U X ∧ ∀ i, M.mem i U ↔ M.mem i D ∧ w X A i := by
  have q : AdmittedTest M (Indicator M w) := adm.iff (((member M 6 5).some 6).neg)
  have one := num_lt M (show 0 < 1 by decide)
  have zero := h.trans _ h.nat _ (num_mem M 0)
  have u := h.trans _ h.nat _ (num_mem M 1)
  have r := h.trans _ h.nat _ (num_mem M 2)
  obtain ⟨f,fx,m,b⟩ := h.choice _ q _ dx _ r _ ax (by
    intro i _
    by_cases t : w X A i
    · exact ⟨_,num_lt M (show 0 < 2 by decide),
        fun _ ⟨x,_,x0⟩ => M.laws.empty_spec x x0,fun _ => t⟩
    exact ⟨_,num_lt M (show 1 < 2 by decide),
      fun a => (t a).elim,fun a => (a ⟨_,zero,one⟩).elim⟩)
  obtain ⟨U,ux,k⟩ := h.domains _ dx _ u _ fx
  refine ⟨_,ux,fun i => (k _).trans (and_congr_right fun id' => ?_)⟩
  rw [show w X A i ↔ _ from b i id']
  constructor
  · rintro ⟨x,x1,ex⟩ ⟨y,_,yy⟩
    rw [map_at m ex] at yy
    rcases (M.mem_succ _ _).mp x1 with x0|e
    · exact M.laws.empty_spec _ x0
    exact M.laws.empty_spec _ (e ▸ yy)
  intro no
  have two := (m.2 _ id').1
  rcases (M.mem_succ _ _).mp two with a|e
  · exact ⟨_,a,(m.2 _ id').2⟩
  exact (no ⟨_,zero,e.symm ▸ one⟩).elim
end IU13B1.Neeman
