import IU225Targets
open IU16410 IU823FO Classical
noncomputable section
namespace IU225.Necessity
open IU225.Avoid IU225.Shuffle IU823FO.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
variable {A B : ListCode M} {a b c d E F H Z : M.obj} {q x y z i j : N M}

open IU225.AEToFull
namespace Chart
open IU222FO
variable {I r J : M.obj}

/-- Failure of recovery under omission of j, restricted to actual
output degrees that compute *none* of the sampled input coordinates. -/
def Loss (M : Model.{u}) (I a H j r : M.obj) :=
  ∃ x : Real M, M.mem (degree x) (Output M I a H r) ∧
    support M I a r (degree x) = M.empty ∧
    ¬ Lives M I (erase M I j) a H r (degree x)

theorem lossD {Γ : Type u} {C : Ctx M Γ} {j r : Γ → M.obj}
    (I a H : M.obj) (hj : V C j) (hr : V C r) :
    D C (fun z => Loss M I a H (j z) (r z)) := by
  unfold Loss Output erase single
  repeat' first | with_reducible apply d_support | fb1

/-- A live head with least possible address bound cannot lose its
last address. The least element is taken in the model's omega. -/
theorem last_address {x : Real M}
    (cap : ∃ L, Head M (nativeSites A) L ∧
      Lives M (nativeSites A) L a H r (degree x))
    (sh : ∀ L, Head M (nativeSites A) L → ∀ j, M.mem j (nativeSites A) →
      Shrink M (nativeSites A) L a H j r)
    (nf : ¬ Lives M (nativeSites A) M.empty a H r (degree x)) :
    ∃ j, M.mem j (nativeSites A) ∧
      ¬ Lives M (nativeSites A) (erase M (nativeSites A) j) a H r (degree x) := by
  let I := nativeSites A
  let P := fun n : N M => ∃ L, Head M I L ∧ Lives M I L a H r (degree x) ∧
    ∀ i, Has L i → i < n
  have ex : ∃ n, P n := by
    obtain ⟨L,b,p⟩ := cap
    obtain ⟨n,e,t⟩ := b.2
    refine ⟨reach M e n,L,b,p,fun i hi => ?_⟩
    obtain ⟨j,hj,k⟩ := (t i.v).mp hi
    have u := (reach_spec e n).2 j hj
    rw [val,k,asN_v] at u; exact u
  obtain ⟨n,⟨L,b,p,s⟩,mn⟩ := least (P:=P) (by unfold P Has; fb222) ex
  rcases casesN n with rfl|⟨i,rfl⟩
  · have e : L = M.empty := by
      apply M.ext
      intro z
      refine ⟨fun hz => ?_,fun hz => (M.empty_spec z hz).elim⟩
      have ok := ((native_sites_spec A z).mp (b.1 _ hz)).1
      exact (lt0 _ (s ⟨z,ok⟩ hz)).elim
    exact (nf (e ▸ p)).elim
  have hi : M.mem i.v L := by
    apply byContradiction
    intro k
    exact mn i (IU823FO.next i) ⟨L,b,p,fun j hj =>
      (ltS.mp (s j hj)).resolve_left fun e => k (e ▸ hj)⟩
  have u := b.1 _ hi
  refine ⟨_,u,fun y => mn i (IU823FO.next i) ⟨_,head_erase b i.v,sh _ b _ u hi x p y,?_⟩⟩
  intro j hj
  obtain ⟨l,ne⟩ := (erase_spec _ _ _ _).mp hj
  exact (ltS.mp (s j l)).resolve_left fun e => ne (congrArg N.v e)

theorem empty_lives {t : M.obj} (h : Lives M I M.empty a H r t) :
    Typical M I (fun z => M.mem t (Output M I a H z)) := by
  have e : diff M I M.empty = I := M.ext _ _ fun i =>
    (diff_spec M I M.empty i).trans (and_iff_left (M.empty_spec i))
  rw [Lives,conditional_iff,e] at h
  apply h.imp
  intro z hz u
  have z' : splice M I M.empty r z = z := by
    apply rows_eq (spliced _ _ _ _ _) hz
    intro j hj
    rw [splice_at hj,ite_eq_right (M.empty_spec j)]
  rwa [z'] at u

/-- A positive probability of loss is tested with the original
internal product null ideal, without a choice of a typical sample. -/
theorem omit_or_constant (ad : AD M) (A : ListCode M)
    (h : IU222FO.FiniteOutput M (nativeSites A) H)
    (k : Typical M (nativeSites A) (fun r =>
      M.mem M.empty (family M (nativeSites A) a H r))) :
    (∃ x : Real M, Typical M (nativeSites A)
      (fun r => M.mem (degree x) (Output M (nativeSites A) a H r))) ∨
    ∃ j, M.mem j (nativeSites A) ∧
      Positive M (nativeSites A) (Loss M (nativeSites A) a H j) := by
  let I := nativeSites A
  have c : CountableIn M I := ⟨nativeNumbering A,native_numbered A⟩
  have m := fair_facts_of_ad M ad
  apply or_iff_not_imp_right.mpr
  intro bad
  have safe : Typical M I (fun r => ∀ j, M.mem j I → ¬Loss M I a H j r) := by
    apply m.simultaneous c c
    · exact (lossD _ _ _ (V.root M).up (V.last _)).neg
    intro j hj
    have b : Null M I (Loss M I a H j) := byContradiction fun e => bad ⟨j,hj,e⟩
    exact b.subset fun _ _ u => byContradiction u
  have sh : Typical M I (fun r => ∀ L, Head M I L → ∀ j, M.mem j I →
      Shrink M I L a H j r) := by
    apply all_heads m c
    · repeat' first | with_reducible apply d_shrink | fo1
    intro L l
    apply m.simultaneous c c
    · apply d_shrink <;> fo
    intro j _
    exact direct_shrink m c h l a j
  obtain ⟨Y,w,y⟩ := real_list_graph h a
  have cap := finite_capture h w (IU223FO.Lists.capture_of_ad ad c Y y)
  obtain ⟨r,_,p,v,u,d⟩ := IU222FO.realize m c (typical_pair k
    (typical_pair cap (typical_pair sh safe)))
  obtain ⟨z,hz,e⟩ := (family_spec _ _ _ _ _ _).mp p
  obtain ⟨x,rfl⟩ := (h _ (draw_degrees _ _ _ _)).2 z hz
  refine ⟨x,empty_lives (r:=r) ?_⟩
  apply byContradiction
  intro nf
  obtain ⟨j,hj,t⟩ := last_address (A:=A) (v _ hz) u nf
  exact d j hj ⟨x,hz,e.symm,t⟩

end Chart

end IU225.Necessity
