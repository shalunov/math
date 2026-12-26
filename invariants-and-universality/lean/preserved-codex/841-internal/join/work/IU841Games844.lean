import IU841Borel844
import IU844Fresh
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}

open IU842 (mass)
variable {T A B : M}
variable {P p t U V W J R : M}
variable {F : M}
open IU844 (Maps App Graph)
variable {i j k b Z D : M}


theorem player844 (z : d.ZF) (turn : ∀ i j, d.N i → sc i j → (E j t ↔ ¬ E i t))
    (ni : d.N i) (it : E i t) : IU844.Even d.w i ↔ E d.z t := by
  have a := zf844 z
  have w := omega844 z
  obtain ⟨D,dbl⟩ := a.doubleRun w
  have e : ∀ n, d.N n → ∀ j, ap D n j → (E j t ↔ E d.z t) := by
    apply z.natInd (fun n => ∀ j, ap D n j → (E j t ↔ E d.z t))
    · change Form.P (fun v : Fin 1 → M => ∀ j, ap D (v 0) j → (E j t ↔ E d.z t))
      apply Form.all
      exact Form.imp (Form.apDef (Form.param _) (Form.varAt _) (Form.varAt _))
        (Form.equiv (Form.mem (Form.varAt _) (Form.param _)) (Form.mem (Form.param _) (Form.param _)))
    · intro j zj
      rw [dbl.1.1.unique zj (dbl.2.1 d.z (zf842 z).empty)]
    · intro n k nn nk ih j kj
      obtain ⟨u,nu⟩ := dbl.1.1.total nn
      obtain ⟨b,c,ub,bc,kc⟩ := dbl.2.2 _ _ _ nn nk nu
      have nw := dbl.1.2 _ _ nn nu
      rw [dbl.1.1.unique kj kc,turn _ _ (nextN z nw ub) bc,turn _ _ nw ub,not_not,ih _ nu]
  rcases dbl.parity a w ni with ⟨n,di⟩|⟨n,j,dj,ji⟩
  · exact iff_of_true (dbl.even a w di) ((e n (dbl.1.1.domain di) _ di).mp it)
  · have nn := dbl.1.1.domain dj
    exact iff_of_false (dbl.odd a w dj ji)
      (fun y => (turn _ _ (dbl.1.2 _ _ nn dj) ji).mp it ((e n nn j dj).mpr y))

theorem ad844 (h : d.Inputs K) : IU844.AD d.w := by
  intro A aa
  obtain ⟨t,s,st,turn,fs,win⟩ := h.ad _ (fun x e => maps844.mp (aa x e))
  have w : IU844.Wins d.w A s (E d.z t) := by
    obtain ⟨B,bb⟩ := histSpace h.zf fs
    refine ⟨⟨B,?_,maps844.mpr ?_⟩,?_⟩
    · intro f
      exact (bb _).trans (exists_congr fun _ => and_congr_right fun _ => maps844.symm)
    · rw [show el B = d.hist from funext fun f => propext (bb f)]
      exact fs
    · intro p mp fl
      have fp := maps844.mp mp
      apply win _ fp
      intro i a k it fa sa ak
      apply fl i (st _ it) (player844 h.zf turn (st _ it) it) _ (maps844.mpr fa) _ _ ak
      intro j ji b
      exact (prefixValue fp fa sa j b).trans (and_iff_right ji)
  by_cases e : E d.z t
  · rw [eq_true e] at w
    exact .inl ⟨s,w⟩
  · rw [eq_false e] at w
    exact .inr ⟨s,w⟩
end
end IU841.Link
