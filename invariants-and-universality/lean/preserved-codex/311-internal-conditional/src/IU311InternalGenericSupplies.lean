import IU311InternalRelocatedGood

open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2350000
set_option maxRecDepth 7900

variable {d f layout x : M.obj}

theorem finitePart_small (n w : N M) :
    Small M (finitePart M d f n w) := by
  let r (i : M.obj) := slotInverse M d f (look w (asN M i))
  have rv : V (base M) r := vSlotInverse ((Num.const w).look (Num.norm (V.root M)))
  obtain ⟨s,hs⟩ := IU823FO.replace n.v rv
  have small := (small_nat n).image rv (b:=s)
    (fun y => (hs y).trans (exists_congr fun _ => and_congr_right fun _ => eq_comm))
  apply small.subset
  intro t ht
  obtain ⟨_,i,hi,eq⟩ := (mem_finitePart n w t).mp ht
  exact (hs _).mpr ⟨i.v,hi,by rw [show r i.v = slotInverse M d f (look w (asN M i.v)) from rfl,asN_v,eq]⟩

theorem residual_unique_slot {i j : M.obj} (ad : AD M)
    (fi : Injects M d f) (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega)
    (idi : M.mem i d) (idj : M.mem j d) (neq : i ≠ j) :
    Residual M d M.empty (fun x => read M x i ≠ read M x j) := by
  let a := M.singleton i
  have sub : M.sub a d := fun k hk => (singleton_iff _ _).mp hk ▸ idi
  apply full_FromSlices ad sub fi fn' _ (by obj311)
  intro p hp
  have o := avoid_point (d:=a) idj (fun h => neq ((singleton_iff _ _).mp h).symm) p (read M p i)
  refine o.mono fun y hy ne eq => ne ?_
  have e := agrees_fixed sub hy i ((singleton_iff _ _).mpr rfl)
  exact eq.symm.trans e

def distinctSourceTest (M : Model.{u}) (d f : M.obj) (z : N M) (x : M.obj) :=
  let i := slotInverse M d f (lo z)
  let j := slotInverse M d f (hi z)
  M.mem i d → M.mem j d → i ≠ j → read M x i ≠ read M x j

theorem dDistinctSourceTest {Γ : Type u} {A : Ctx M Γ} {z : Γ → N M} {x : Γ → M.obj}
    (hz : Num A z) (hx : V A x) :
    D A (fun t => distinctSourceTest M d f (z t) (x t)) := by
  unfold distinctSourceTest
  let i := vSlotInverse (d:=d) (f:=f) hz.lo
  let j := vSlotInverse (d:=d) (f:=f) hz.hi
  exact (i.mem (V.const d)).imp ((j.mem (V.const d)).imp ((i.eq j).neg.imp ((hx.rd i).eq (hx.rd j)).neg))

theorem injective_board_generic (ad : AD M) (fi : Injects M d f)
    (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega) :
    Residual M d M.empty (Injects M d) := by
  let F (z x : M.obj) := distinctSourceTest M d f (asN M z) x
  have dn : D (base M).up (fun t => F t.1 t.2) :=
    dDistinctSourceTest (Num.norm (V.root M)).up (V.last (base M))
  have hh (z : N M) : Residual M d M.empty (F z.v) := by
    unfold F
    rw [asN_v]
    let i := slotInverse M d f (lo z)
    let j := slotInverse M d f (hi z)
    have tmp : Residual M d M.empty (fun x => M.mem i d → M.mem j d → i ≠ j → read M x i ≠ read M x j) := by
      by_cases e : M.mem i d ∧ M.mem j d ∧ i ≠ j
      · exact (residual_unique_slot ad fi fn' e.1 e.2.1 e.2.2).mono fun _ _ a _ _ _ => a
      · exact plain fun _ _ h k n => (e ⟨h,k,n⟩).elim
    exact tmp
  refine (marked_omegaMeet_of_AD ad (empty_mark M d) fi fn' F dn hh).mono fun x hx h i j hi hj e => ?_
  let a := asN M (read M f i)
  let b := asN M (read M f j)
  have z := h (cp a b)
  unfold F distinctSourceTest at z
  rw [asN_v] at z
  dsimp only at z
  rw [lo_cp,hi_cp,slotInverse_value fi hi (fn' _ hi),slotInverse_value fi hj (fn' _ hj)] at z
  exact Classical.byContradiction fun neq => z hi hj neq e

def richSupplyTest (M : Model.{u}) (d layout f : M.obj) (z : N M) (x : M.obj) :=
  let i := slotInverse M d f (lo z)
  let ban := finitePart M d f (lo (lo (hi z))) (lo (hi z))
  let w := hi (hi z)
  M.mem i d → ∃ j, M.mem j d ∧ ¬ M.mem j ban ∧ read M layout j = read M layout i ∧
    IU821FO.InCyl (view M (read M x j)) w

theorem dRichSupplyTest {Γ : Type u} {A : Ctx M Γ} {z : Γ → N M} {x : Γ → M.obj}
    (hz : Num A z) (hx : V A x) :
    D A (fun t => richSupplyTest M d layout f (z t) (x t)) := by
  unfold richSupplyTest
  let i := vSlotInverse (d:=d) (f:=f) hz.lo
  let b := vFinitePart (d:=d) (f:=f) hz.hi.lo.lo hz.hi.lo
  apply D.imp (i.mem (V.const d))
  apply D.ex
  let j := V.last A
  exact (j.mem (V.const d)).and ((j.mem b.up).neg.and
    ((((V.const layout).rd j).eq ((V.const layout).rd i.up)).and
      (IU821FO.inCylD (RV.view (hx.up.rd j)) hz.up.hi.hi)))

theorem supplies_generic (ad : AD M) (fi : Injects M d f)
    (fn' : ∀ i, M.mem i d → M.mem (read M f i) M.omega) (rich : Rich M d layout) :
    Residual M d M.empty (fun x => ∀ i, M.mem i d → ∀ a, Small M a → M.sub a d →
      ∀ w : N M, ∃ j, M.mem j d ∧ ¬ M.mem j a ∧ read M layout j = read M layout i ∧
        IU821FO.InCyl (view M (read M x j)) w) := by
  let F (z x : M.obj) := richSupplyTest M d layout f (asN M z) x
  have de : D (base M).up (fun t => F t.1 t.2) :=
    dRichSupplyTest (Num.norm (V.root M)).up (V.last (base M))
  have each (z : N M) : Residual M d M.empty (F z.v) := by
    unfold F
    rw [asN_v]
    let i := slotInverse M d f (lo z)
    let ban := finitePart M d f (lo (lo (hi z))) (lo (hi z))
    let w := hi (hi z)
    by_cases id' : M.mem i d
    · let U := cut M (Boards M d) (richSupplyTest M d layout f z)
      have spec (x) (hx : ArrayOn M d x) : M.mem x U ↔ richSupplyTest M d layout f z x :=
        (mem_cut _ (dRichSupplyTest (Num.const z) (V.root M)) _).trans
          (and_iff_right ((mem_boards _ _).mpr hx))
      have op : OpenRel M d M.empty U := by
        intro x hx hit
        obtain ⟨j,jd,notb,same,yes⟩ := (spec x hx.1).mp hit id'
        refine ⟨M.singleton j,small_one _,fun _ h => (singleton_iff _ _).mp h ▸ jd,lo w,
          fun y hy cy => (spec y hy.1).mpr fun _ => ⟨j,jd,notb,same,yes.transfer ?_⟩⟩
        exact view_agrees (hx.1.2 _ jd) (hy.1.2 _ jd) (fun k hk =>
          cy j ((singleton_iff _ _).mpr rfl) k hk)
      have den : DenseRel M d M.empty U := by
        intro x hx a ha ad n
        obtain ⟨j,jd,new,same⟩ := rich i id' (plusSet M a ban) (ha.union (finitePart_small _ _))
        obtain ⟨r,hr⟩ := IU821FO.realize w
        let value (k : M.obj) := if k = j then r.v else read M x k
        obtain ⟨y,hy,ey⟩ := map_exists d (f:=value) (by unfold value; apply V.ite <;> obj311)
        have arr : ArrayOn M d y := by
          refine ⟨hy,fun k kd => ?_⟩
          rw [ey _ kd]
          unfold value
          split
          · exact (real_iff _ _).mpr ⟨r,rfl⟩
          · exact hx.1.2 _ kd
        refine ⟨y,⟨arr,empty_sub _⟩,?_,(spec y arr).mpr (fun _ => ?_)⟩
        · intro k ka v hv
          rw [ey _ (ad _ ka)]
          unfold value
          rw [ite_eq_right (show k ≠ j from fun e => new ((plus_mem _ _ _ _).mpr (.inl (e ▸ ka))))]
        · refine ⟨j,jd,fun h => new ((plus_mem _ _ _ _).mpr (.inr h)),same,?_⟩
          rwa [ey _ jd,show value j = r.v from ite_eq_left rfl,view_eq]
      exact (often_mem op den).mono fun x hx h => (spec x hx.1).mp h
    · exact plain fun _ _ h => (id' h).elim
  refine (marked_omegaMeet_of_AD ad (empty_mark M d) fi fn' F de each).mono fun x hx pass i hi a ha hd w => ?_
  obtain ⟨n,p,r⟩ := finite_roster ha
  let dcode := slotRosterWord M f p n
  have len : lo dcode = n := lo_tab _ _
  obtain ⟨a',_⟩ := finite_word_readback fi fn' hd r
  let i' := asN M (read M f i)
  have h := pass (cp i' (cp dcode w))
  unfold F richSupplyTest at h
  rw [asN_v] at h
  dsimp only at h
  rw [lo_cp,hi_cp,lo_cp,hi_cp,slotInverse_value fi hi (fn' _ hi),len,a'] at h
  exact h hi

end IU311Internal

#print axioms IU311Internal.injective_board_generic
#print axioms IU311Internal.supplies_generic
