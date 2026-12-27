import IUS73Classes
/-! A failure on an essential row localizes to a diffuse Borel observation
missing a single fixed parameter. All representatives outside one coded
exceptional set are covered. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

variable {K : M.obj} {c : Real M}

def lowAt (b : Real M) (B : M.obj) := ∀ y, degree y = B → LowOver b y

theorem lowAtD (b : Real M) {f : Γ → M.obj} (h : V A f) :
    D A fun t => lowAt b (f t) := by
  apply IU881.allR
  let y := RV.view (V.last A)
  exact ((V.degree y).eq h.up).imp (lowD (RV.const _) y)

def Obstruction (K : M.obj) (b c : Real M) :=
  Maps M (degrees M) (degrees M) K ∧
  Atomless K c ∧
  (∀ w : Real M, Fair M fun t => ∀ y, degree y = draw K c t → ¬TLe y w) ∧
  ∃ G : M.obj, ∃ C E : Real M, Borel G C ∧ Small E ∧
    (∀ t, ¬AllOpen E t → ∀ y, Rel G t y →
      degree y = draw K c t ∧ LowOver b y ∧ ¬TLe c y ∧ countableClass (M:=M) (degree y)) ∧
    ∀ t u y z, ¬AllOpen E t → ¬AllOpen E u → Rel G t y → Rel G u z →
      degree (join c t) = degree (join c u) → degree y = degree z

theorem coded_obstruction (ad : AD M) (m : Maps M (degrees M) (degrees M) K)
    (s : Atomless K c) (v : Fair M fun t => lowAt b (draw K c t))
    (u : Fair M fun t => ¬Below c (draw K c t)) : Obstruction K b c := by
  obtain ⟨G,C,g,r⟩ := draw_graph ad m c
  let P := fun t => (∀ y, Rel G t y → degree y = draw K c t) ∧
      lowAt b (draw K c t) ∧ ¬Below c (draw K c t)
  have d : Region M P := by
    intro Δ A t x
    let f := drawV (V.const K) (RV.const c) x
    refine D.and ?_ ((lowAtD b f).and (belowD (RV.const c) f).neg)
    apply IU881.allR
    let y := RV.view (V.last A)
    exact (relD (V.const G) x.up y).imp ((V.degree y).eq f.up)
  obtain ⟨E,e,w⟩ := (fair_bank ad d).mp (fair_both r (fair_both v u))
  refine ⟨m,s,avoids_cone ad s,G,C,E,g,e,?_,?_⟩
  · intro t l y f
    have a₀ := w t l
    have q := a₀.1 y f
    refine ⟨q,a₀.2.1 y q,fun p => a₀.2.2 ?_,countable_fibre y⟩
    rw [← q]; exact (below_iff _ _).mpr p
  intro t u y z l j p q a₀
  exact ((w _ l).1 _ p).trans ((congrArg (read M K) a₀).trans ((w _ j).1 _ q).symm)

theorem residual_halves (ad : AD M) (m : Maps M (degrees M) (degrees M) K)
    (s : Atomless K c) (v : Fair M fun t => lowAt b (draw K c t))
    (u : Fair M fun t => ¬Below (join c t) (draw K c t)) :
    Fair M fun x => Obstruction K b (join c x) := by
  have p := sections ad (P:=fun t => lowAt b (draw K c t))
    (fun t => lowAtD b (drawV (V.const _) (RV.const _) t)) v
  apply fair_mono (fair_both (diffuse_half ad s) (fair_both p (missing_half ad u)))
  intro x h
  exact coded_obstruction ad m h.1 (by simpa only [draw_split] using h.2.1) h.2.2

def suspects (I a H : M.obj) (b : Real M) (i : N M) :=
  Fair M fun x => Fair M fun u =>
    Obstruction (frozen I a H i x) b (join (param a i) u)

theorem missing_suspects (ad : AD M) (d : lists M I a) (h : ImageLaw I a H b)
    {i : N M} (e : M.mem i.v (essentials I a H)) (f : ¬ Fair M (hits I a H i)) :
    suspects I a H b i := by
  have miss := (zero_one ad (P:=hits I a H i) (fun t => hitsD _ _ _ (Num.const _) t)
    (hits_stable _ _ _ _)).resolve_left f
  have v := fresh_sections ad i (P:=fun t => lowAt b (output I a H t))
    (fun t => lowAtD _ (outD _ _ _ t)) (output_low ad h)
  have r := fresh_sections ad i (P:=fun t => ¬hits I a H i t)
    (fun t => (hitsD _ _ _ (Num.const _) t).neg) miss
  apply fair_mono (fair_both (active_atomless ad d e) (fair_both v r))
  intro x q
  apply residual_halves ad (frozen_maps h i x) q.1
  · simpa only [draw_eq d] using q.2.1
  simpa only [hits,IU873.input,resample_same,draw_eq d] using q.2.2

theorem suspects_miss (ad : AD M) (d : lists M I a) {i : N M} (p : suspects I a H b i) :
    ¬ Fair M (hits I a H i) := by
  intro h
  have v := fresh_sections ad i (P:=hits I a H i)
    (fun t => hitsD _ _ _ (Num.const _) t) h
  obtain ⟨x,r,s⟩ := fair_nonempty (fair_both p v)
  let K := frozen I a H i x
  let c := param a i
  have q : Fair M (fun y => Below (join c y) (draw K c y)) := by
    simpa only [K,c,hits,IU873.input,resample_same,draw_eq d] using s
  have z := sections ad (P:=fun y => Below (join c y) (draw K c y))
    (fun y => belowD (joinV (RV.const _) y) (drawV (V.const _) (RV.const _) y)) q
  obtain ⟨u,o,w⟩ := fair_nonempty (fair_both r z)
  obtain ⟨_,_,_,G,C,E,g,e,l,_⟩ := o
  obtain ⟨t,a₀,t₀⟩ := fair_nonempty (fair_both w (small_fair e (P:=fun t => ¬AllOpen E t)
    (fun _ => id)))
  obtain ⟨y,j⟩ := g.2.1 t
  have f := l t t₀ y j
  have b₀ : degree y = draw K c (join u t) := by rw [draw_split];exact f.1
  have g₀ := (join_iff _ _ _).mp (a₀ y b₀)
  exact f.2.2.1 (join_le g₀.1 ((join_l _ _).trans g₀.2))
end IU873Support
