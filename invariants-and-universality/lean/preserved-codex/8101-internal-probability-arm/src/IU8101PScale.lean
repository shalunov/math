import IU8101PLambda
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {W μ ν c E F : M.obj} {f : M.obj → M.obj}

theorem native_diff_add (m : BorelProbability M μ) (e : Native M E) (a : Native M F)
    (s : M.sub F E) :
    read M μ E = CutAdd M (read M μ (ClopenDiff M E F)) (read M μ F) := by
  have t : TapeUnion M (ClopenDiff M E F) F = E := by
    apply M.ext
    intro x
    rw [tapeUnion_spec,clopenDiff_spec]
    exact ⟨fun h => h.elim And.left (s x),fun h =>
      (Classical.em (M.mem x F)).elim Or.inr (fun l => .inl ⟨h,l⟩)⟩
  have h := probability_add_two m (borel_diff_two e a) a
    (fun _ h => ((clopenDiff_spec _ _ _).mp h.1).2 h.2)
  rwa [t] at h

theorem bounded_cancel {a b t : M.obj} (i : M.mem a (NumberCuts M)) (j : M.mem b (NumberCuts M))
    (k : M.mem t (NumberCuts M)) (r : M.sub a (CutOne M)) (s : M.sub b (CutOne M))
    (u : M.sub t (CutOne M)) (e : CutAdd M a t = CutAdd M b t) : a = b :=
  M.ext _ _ fun x => ⟨bounded_cut_cancel _ _ _ i j k r s u (fun _ h => e ▸ h) x,
    bounded_cut_cancel _ _ _ j i k s r u (fun _ h => e.symm ▸ h) x⟩

theorem bounded_scale (n : BorelProbability M ν) (a : Native M E)
    (k : M.mem c (NumberCuts M)) (u : M.sub c (CutOne M)) :
    M.sub (CutMul M c (read M ν E)) (CutOne M) := by
  have h := cut_mul_mono_right_slice k (n.1.2 _ a) (cutOne_mem M) (probability_cut_bounded n a)
  rw [cut_mul_one k] at h
  exact fun _ b => u _ (h _ b)

theorem scaled_extension (m : BorelProbability M μ) (n : BorelProbability M ν)
    (k : M.mem c (NumberCuts M)) (u : M.sub c (CutOne M))
    (v : Internal M f) (g : ∀ E, Native M E → Native M (back M W f E))
    (cy : ∀ l : N M, ∀ r : Real M,
      read M μ (back M W f (TapeCylinder M l r)) = CutMul M c (read M ν (TapeCylinder M l r))) :
    ∀ E, Native M E → read M μ (back M W f E) = CutMul M c (read M ν E) := by
  apply by_cylinders (P:=fun E => read M μ (back M W f E) = CutMul M c (read M ν E)) _ _ cy
  · intro X Y x y s a b
    have sub : M.sub (back M W f Y) (back M W f X) := fun z h =>
      (back_spec v _ _ _).mpr (((back_spec v _ _ _).mp h).imp_right (s _))
    have eq : back M W f (ClopenDiff M X Y) = ClopenDiff M (back M W f X) (back M W f Y) := by
      apply M.ext
      intro z
      simp only [back_spec v,clopenDiff_spec]
      by_cases h : M.mem z W <;> simp [h]
    have d := borel_diff_two x y
    have t := g _ d
    have j := g _ y
    apply bounded_cancel (m.1.2 _ t) (cutMul_mem k (n.1.2 _ d)) (m.1.2 _ j)
      (probability_cut_bounded m t) (bounded_scale n d k u) (probability_cut_bounded m j)
    rw [eq,←native_diff_add m (g _ x) j sub,a,native_diff_add n x y s,
      cut_left_distrib k (n.1.2 _ d) (n.1.2 _ y),b]
  · intro G t dis h
    let H := tab M M.omega (fun i => back M W f (read M G i))
    have r : On M M.omega H ∧ ∀ i, M.mem i M.omega → read M H i = back M W f (read M G i) :=
      tab_spec _ (backV v W ((V.const G).rd (V.root M)))
    have b : IU882.Maps M M.omega (ActualBorel M) H :=
      ⟨r.1,fun i a => by rw [r.2 _ a];exact g _ (t.2 _ a)⟩
    have hd : DisjointRoster M H := by
      intro i j l x e
      rw [r.2 _ i.ok,r.2 _ j.ok,back_spec v,back_spec v] at e
      exact dis i j l _ ⟨e.1.2,e.2.2⟩
    have e : back M W f (RosterUnion M G) = RosterUnion M H := by
      apply M.ext
      intro z
      rw [back_spec v,roster_joins b,roster_joins t]
      exact ⟨fun ⟨a,i,o⟩ => ⟨i,by rw [r.2 _ i.ok,back_spec v];exact ⟨a,o⟩⟩,
        fun ⟨i,o⟩ => by rw [r.2 _ i.ok,back_spec v] at o; exact ⟨o.1,i,o.2⟩⟩
    rw [e,m.2.2.2 H b hd,n.2.2.2 G t dis]
    apply countable_cut_sum_scale (probability_values_maps n t) (probability_values_maps m b) k
    intro i
    rw [values_read,values_read,r.2 _ i.ok,h]
  · exact fun a => ((V.const μ).rd (backV v _ a)).eq
      (vCutOp true (V.const c) ((V.const ν).rd a))
  have e : back M W f M.empty = M.empty := M.ext _ _ fun z =>
    (back_spec v _ _ z).trans (iff_of_false (fun a => M.empty_spec _ a.2) (M.empty_spec z))
  rw [e,m.2.1,n.2.1,cut_mul_zero k]

end IU8101.FO.Probability
