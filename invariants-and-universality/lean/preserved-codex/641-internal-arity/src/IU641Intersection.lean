import IU641ZeroOne
import IU641Fusion
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


theorem intersect_codes (ad : AD M) {s : M.obj}
    (all : ∀ n, M.mem (arr M s n) (largeSets M)) :
    ∃ V, M.mem V (largeSets M) ∧ ∀ n, M.sub V (arr M s n) := by
  obtain ⟨C,e⟩ := IU823FO.seq_exists M (f:=fun i => covers M (arr M s i))
    (coversV ((V.const s).rd (Num.norm (V.root M)).v))
  have ne (i : N M) : ∃ r : Real M, M.mem r.v (read M C i.v) := by
    obtain ⟨r,h⟩ := ((large_spec M _).mp (all i)).2
    rw [e]
    exact ⟨⟨r,(M.power_spec _ _).mp h.1⟩,(covers_spec M _ _).mpr h⟩
  obtain ⟨r,⟨R,g⟩,a⟩ := countable_choice_reals M ad C ne
  have good (i : N M) : WitnessOpen M (arr M s i) (arr M R i) := by
    have h := a i
    rw [e] at h
    unfold arr; rw [seq_read g]
    exact (covers_spec M _ _).mp h
  let pred' (n : N M) := M.mem (cp (hi (lo n)) (hi n)).v (arr M R (lo (lo n)))
  obtain ⟨z,h⟩ := sep M.omega (p:=fun x => pred' (asN M x)) (by unfold pred' arr; fd)
  have eq (k w : N M) :
      M.mem (cp k w).v z ↔ M.mem (cp (hi k) w).v (arr M R (lo k)) := by
    rw [h,and_iff_right (N.ok _),asN_v]
    unfold pred'
    rw [lo_cp,hi_cp]
  have d : DenseCode M z := by
    intro n w
    obtain ⟨t,p,l⟩ := (good (lo n)).2.1 (hi n) w
    exact ⟨t,p,(eq _ _).mpr l⟩
  obtain ⟨b,hb⟩ := sep (cantor M) (p:=Through M z) (by unfold Through; fw)
  have m : M.mem b (largeSets M) := (large_spec M _).mpr
    ⟨fun y hy => ((hb _).mp hy).1,z,(M.power_spec _ _).mpr
      (fun y hy => ((h _).mp hy).1),d,fun y hy v => (hb _).mpr ⟨hy,v⟩⟩
  refine ⟨b,m,?_⟩
  intro n y hy
  obtain ⟨gy,u⟩ := (hb _).mp hy
  apply (good n).2.2 _ gy
  intro k
  obtain ⟨t,l,v⟩ := u (cp n k)
  rw [eq,lo_cp,hi_cp] at l
  exact ⟨_,l,v⟩

theorem large_pair (ad : AD M) {U V : M.obj} (u : M.mem U (largeSets M))
    (v : M.mem V (largeSets M)) : ∃ Z, M.mem Z (largeSets M) ∧ M.sub Z U ∧ M.sub Z V := by
  obtain ⟨s,h⟩ := IU823FO.seq_exists M (f:=fun i => if i = 0 then U else V)
    (by apply IU823FO.V.ite <;> fo)
  obtain ⟨z,a,b⟩ := intersect_codes ad (s:=s) (fun n => by
    rw [arr,h]; split <;> assumption)
  have e := b 0
  have f := b (S 0)
  rw [arr,h,ite_eq_left rfl] at e
  rw [arr,h,ite_eq_right (sn _)] at f
  exact ⟨_,a,e,f⟩

def sideBit (M : Model.{u}) (U f : M.obj) (n : N M) (x : M.obj) :=
  M.mem x U ∧ M.mem n.v (read M f x)

def region (M : Model.{u}) (U f : M.obj) (n : N M) :=
  pick M.empty fun b => ∀ x, M.mem x b ↔ M.mem x (cantor M) ∧ sideBit M U f n x

def deciding (M : Model.{u}) (Z : M.obj) :=
  pick M.empty fun b => ∀ x, M.mem x b ↔ M.mem x (cantor M) ∧
    (M.mem x Z ↔ M.mem Z (largeSets M))

theorem regionV (U f : M.obj) {n : Γ → N M} (h : Num A n) :
    V A (fun a => region M U f (n a)) := by
  unfold region
  apply V.pick (V.const _)
  unfold sideBit
  fo

theorem decidingV {Z : Γ → M.obj} (h : V A Z) :
    V A (fun a => deciding M (Z a)) := by
  unfold deciding
  apply V.pick (V.const _)
  fo

theorem region_spec (M : Model.{u}) (U f : M.obj) (n : N M) (x : M.obj) :
    M.mem x (region M U f n) ↔ M.mem x (cantor M) ∧ sideBit M U f n x := by
  apply pick_set
  apply sep
  unfold sideBit
  fo

theorem deciding_spec (M : Model.{u}) (Z x : M.obj) :
    M.mem x (deciding M Z) ↔ M.mem x (cantor M) ∧ (M.mem x Z ↔ M.mem Z (largeSets M)) := by
  apply pick_set
  apply sep
  fo

theorem decides (ad : AD M) {Z : M.obj} (sb : M.sub Z (cantor M)) (h : TailInvariant M Z) :
    M.mem (deciding M Z) (largeSets M) := by
  have b : M.sub (deciding M Z) (cantor M) := fun x hx => ((deciding_spec _ _ _).mp hx).1
  by_cases l : M.mem Z (largeSets M)
  · exact (category_base M ad).2.2.1 _ _ l (fun x hx =>
      (deciding_spec _ _ _).mpr ⟨sb _ hx,iff_of_true hx l⟩) b
  rcases zero_one ad h with ⟨r,g⟩|⟨r,g⟩
  · exact (l (forced_large _ g sb)).elim
  exact (large_spec _ _).mpr ⟨b,r,g.1,g.2.1,fun x hx u =>
    (deciding_spec _ _ _).mpr ⟨hx,iff_of_false (g.2.2 _ hx u).mp l⟩⟩

theorem constant_readout (ad : AD M) {U f : M.obj} (u : M.mem U (largeSets M))
    (inv : TailInvariant M U) (hg : GraphOn M f U (cantor M))
    (respect : ∀ x y, M.mem x U → M.mem y U → E0 M x y → read M f x = read M f y) :
    ∃ V, M.mem V (largeSets M) ∧ M.sub V U ∧
      ∀ x y, M.mem x V → M.mem y V → read M f x = read M f y := by
  have test (n : N M) : TailInvariant M (region M U f n) := by
    intro x y hx hy e
    rw [region_spec,region_spec,and_iff_right hx,and_iff_right hy,sideBit,sideBit]
    have a := inv _ _ hx hy e
    exact ⟨fun q => ⟨a.mp q.1,by rw [← respect x y q.1 (a.mp q.1) e]; exact q.2⟩,
      fun q => ⟨a.mpr q.1,by rw [respect x y (a.mpr q.1) q.1 e]; exact q.2⟩⟩
  obtain ⟨s,g⟩ := IU823FO.seq_exists M (f:=fun i => deciding M (region M U f i))
    (decidingV (regionV _ _ (by fo)))
  obtain ⟨b,hb,e⟩ := intersect_codes ad (s:=s) (fun n => by
    rw [arr,g]
    exact decides ad (fun _ h => ((region_spec _ _ _ _ _).mp h).1) (test n))
  obtain ⟨V,hV,sub,sv⟩ := large_pair ad u hb
  have dec (x) (hx : M.mem x V) (n : N M) :
      M.mem n.v (read M f x) ↔ M.mem (region M U f n) (largeSets M) := by
    have d := e n x (sv x hx)
    rw [arr,g,deciding_spec,region_spec,sideBit,and_iff_right (sub _ hx),and_iff_right
      ((category_base M ad).1 U u _ (sub _ hx))] at d
    rw [and_iff_right ((category_base M ad).1 U u _ (sub _ hx))] at d
    exact d
  refine ⟨V,hV,sub,?_⟩
  intro x y hx hy
  apply Classical.byContradiction
  intro neq
  obtain ⟨n,hit⟩ := real_disagreement (hg.2 _ (sub x hx)) (hg.2 _ (sub y hy)) neq
  exact hit ((dec x hx n).trans (dec y hy n).symm)

theorem nonsmooth (ad : AD M) {L U lift : M.obj} {j : N M}
    (varies : ¬ Generic M (largeSets M) L j)
    (u : M.mem U (largeSets M)) (inv : TailInvariant M U)
    (h : GraphOn M lift U (cantor M))
    (eq : ∀ x, M.mem x U → cls M (read M lift x) = RawAt M L x j) :
    ¬ ∃ f, GraphOn M f U (cantor M) ∧ ∀ x y, M.mem x U → M.mem y U →
      (read M f x = read M f y ↔ E0 M (read M lift x) (read M lift y)) := by
  rintro ⟨f,hf,c⟩
  obtain ⟨e,k⟩ := classifier_obstruction varies h eq c
  exact k (constant_readout ad u inv hf e)

end IU641.FO
