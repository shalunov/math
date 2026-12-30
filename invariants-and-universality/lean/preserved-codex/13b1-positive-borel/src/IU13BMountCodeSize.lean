import IU13BMountCodeHull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace HullCode
variable {f h b c d t' v' w' I' : M.obj}

namespace Book
variable (w : Book M P B A K I) (g : Rules M B A K)
include w

include g

theorem minimal (rc : RegularCut M X α H B) (out : Outputs M I U)
    (stable : Stable M K L) : M.sub U L := by
  intro y u
  by_contra no
  obtain ⟨c,p⟩ := (out y).mp u
  obtain ⟨D,d⟩ := M.cut B (push I (M.env L))
    (fun s => ∃ v, M.atPair (s 1) (s 0) v ∧ ¬ M.mem v (s 2)) (by sets16410)
  change ∀ c, M.mem c D ↔ M.mem c B ∧ ∃ v, M.atPair I c v ∧ ¬ M.mem v L at d
  obtain ⟨a,k,l⟩ := minimal_code rc (fun _ f => ((d _).mp f).1)
    ⟨_,(d _).mpr ⟨(w.typed _ _ p).1,y,p,no⟩⟩
  obtain ⟨_,v,m,bad⟩ := (d _).mp k
  obtain ⟨_,b,q,t,_,e,rfl,op,z⟩ := w.checked g _ _ m
  apply bad
  apply stable b t v op
  intro i x ix
  obtain ⟨j,s,p'⟩ := z.2 _ _ ix
  exact Classical.byContradiction (fun n => l _ _ _ _ e s ((d _).mpr ⟨(w.typed _ _ p').1,x,p',n⟩))

def SelectCode (M : ZFCModel.{0}) : Test M := fun X I c y =>
  graphIn M X I c y ∨ ¬∃ z, M.mem z X ∧ graphIn M X I c z

theorem enumerates (rc : RegularCut M X α H B) (out : Outputs M I U)
    (h : Local M P) (bp : M.mem B P) (up : M.mem U P) (u : M.mem y U) :
    ∃ f, M.mem f P ∧ M.Map f B U ∧ M.Onto f B U := by
  have a : AdmittedTest M (SelectCode M) :=
    (graphIn_adm M 2 4 5 (by decide) (by decide) (by decide)).or
      (((graphIn_adm M 2 4 6 (by decide) (by decide) (by decide)).some 6).neg)
  obtain ⟨f,fp,m,k⟩ := h.choice _ a _ bp _ up _ w.inside (by
    intro c cb
    have cp := h.trans _ bp _ cb
    by_cases e : ∃ z, M.atPair I c z
    · obtain ⟨z,p⟩ := e
      exact ⟨_,(out _).mpr ⟨c,p⟩,.inl ((graphIn_iff h.trans w.inside cp
        (edge_mem h.trans w.inside p)).mpr p)⟩
    exact ⟨y,u,.inr (fun ⟨z,zp,g'⟩ => e ⟨z,(graphIn_iff h.trans w.inside cp zp).mp g'⟩)⟩)
  refine ⟨f,fp,m,?_⟩
  intro z zu
  obtain ⟨c,cz⟩ := (out _).mp zu
  have cb := (w.typed _ _ cz).1
  have cp := h.trans _ bp _ cb
  have zp := h.trans _ up _ zu
  have first := (k _ cb).resolve_right
    (fun e => e ⟨z,zp,(graphIn_iff h.trans w.inside cp zp).mpr cz⟩)
  have p := (graphIn_iff h.trans w.inside cp (h.trans _ up _ (m.2 _ cb).1)).mp first
  exact ⟨c,cb,(w.checked g).functional rc g (w.checked g) p cz⟩
end Book
end HullCode
end IU13B1.Neeman
