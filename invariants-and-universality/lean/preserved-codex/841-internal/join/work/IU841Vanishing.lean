import IU841Exceptions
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


def Miss (X f g n A : M) := ∀ x, IU842.e x A ↔ IU842.e x X ∧ Short f g n x

theorem missSets (r : Rises h X T g) (n : NatI h.zf) :
    ∃ R, IU842.fn R (IU842.N d.w) (allY X) ∧ IU842.capSeq d.w R d.z ∧ IU842.shrinking R ∧
      ∀ i A, ap R i A → ∃ f, ap T i f ∧ Miss X f g n.val A := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  let P (i A : M) := ∃ f, IU842.G T i f ∧ Miss X f g n.val A
  obtain ⟨R,fr,er⟩ := z.assign d.w P (by fm) (allY X) (by
    intro i ni
    obtain ⟨f,⟨_,tf⟩,_⟩ := r.steps.2 _ ni
    obtain ⟨A,aa⟩ := z.sep X (Short f g n.val) (by fm)
    refine ⟨A,⟨f,tf,aa⟩,?_⟩
    rintro B ⟨s,ts,bs⟩
    obtain rfl := apUnique r.steps ts tf
    exact z.ext (fun x => (bs x).trans (aa x).symm))
    (fun _ _ _ ⟨_,_,aa⟩ _ e => ((aa _).mp e).1)
  have rr (i A : M) (ia : ap R i A) : P i A := ((er _ _).mp ia).2
  refine ⟨R,fr,?_,?_,rr⟩
  · intro x
    refine ⟨fun xz => (z.empty _ xz).elim,fun all => ?_⟩
    obtain ⟨A,za⟩ := fr.val z.zero
    have xx := (fr.typed za).2 _ (all _ _ z.zero za)
    apply (eventualClose r n xx ?_).elim
    intro i f ti
    have ni := (apTyped r.steps.1 ti).1
    obtain ⟨B,ib⟩ := fr.val ni
    obtain ⟨s,ts,bs⟩ := rr _ _ ib
    obtain rfl := apUnique r.steps ts ti
    exact ((bs _).mp (all _ _ ni ib)).2
  · intro i j A B ij ia jb x xb
    obtain ⟨f,tf,af⟩ := rr _ _ ia
    obtain ⟨s,ts,bs⟩ := rr _ _ jb
    obtain ⟨xx,sh⟩ := (bs _).mp xb
    have ff := (apTyped r.steps.1 tf).2
    have fs := (apTyped r.steps.1 ts).2
    obtain ⟨a,⟨na,xa⟩,_⟩ := ff.2 _ xx
    obtain ⟨b,⟨nb,xb'⟩,_⟩ := fs.2 _ xx
    obtain ⟨c,⟨_,xc⟩,_⟩ := r.fg.2 _ xx
    have ab : dig h.zf na.1 n ≤ dig h.zf nb.1 n :=
      r.mono _ _ _ _ ij tf ts _ _ _ xa xb' _ _ _ (digitAt h.zf na.1 n) (digitAt h.zf nb.1 n)
    apply (af _).mpr
    refine ⟨xx,(shortIff h ff r.fg xa xc n).mpr ?_⟩
    apply lt_of_le_of_lt _ ((shortIff h fs r.fg xb' xc n).mp sh)
    rw [← NN.addOne,← NN.addOne]
    exact add_le_add ab le_rfl

theorem vanishMiss (r : Rises h X T g) (n : NatI h.zf)
    (lm : IU842.law d.z d.w (allY X) m)
    {a b : Money h.zf} (bd : ∀ i f A, ap T i f → Miss X f g n.val A →
      a ≤ b + mass (zf842 h.zf) m A) : a ≤ b := by
  have z := zf842 h.zf
  by_contra no
  obtain ⟨c,eq⟩ := cashSub h.zf b a (lt_of_not_ge no).le
  obtain ⟨R,fr,cap,shr,rr⟩ := missSets r n
  have zero : c ≤ 0 := by
    apply z.continuityAbove (z.fullField X) lm fr cap shr lm.2.1 c.ok
    intro i A x ia ax
    obtain ⟨f,tf,af⟩ := rr _ _ ia
    have ac := bd _ _ _ tf af
    rw [← eq] at ac
    have cm : c ≤ mass z m A := le_of_add_le_add_left ac
    rw [← z.valMass lm ax]
    exact cm
  apply no
  rw [← eq]
  exact (add_le_add le_rfl zero).trans (add_zero _).le
end
end IU841.Link
