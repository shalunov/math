import IU641PairBase
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


def pickedRow (M : Model.{u}) (F x : M.obj) := read M (read M F (constant M x)) M.empty

theorem pickedV (F : M.obj) {x : Γ → M.obj} (h : V A x) :
    V A (fun a => pickedRow M F (x a)) :=
  ((V.const F).rd (constantV h)).rd (V.const _)

theorem constantClass {x y : M.obj} (e : E0 M x y) : E3 M (constant M x) (constant M y) := by
  intro i
  rw [seq_read (constant_spec _ _),seq_read (constant_spec _ _)]
  exact e

theorem splits0 {x y : M.obj} (e : ¬ E0 M x y) : Splits M (constant M x) (constant M y) 0 := by
  unfold Splits
  rw [seq_read (constant_spec _ _),seq_read (constant_spec _ _)]
  intro n
  exact Classical.byContradiction fun g =>
    e ⟨n,fun j h => Classical.byContradiction fun p => g ⟨j,h,p⟩⟩

theorem splice0 {x y : M.obj} (hx : M.mem x (grid M)) (hy : M.mem y (grid M)) :
    splice M x y 0 = y := by
  apply grid_ext (splice_grid hx hy 0) hy
  intro j
  rw [seq_read (splice_seq _ _ _ _),ite_eq_right (lt0 _)]

/-- Read only the first row of the marked thinning, specializing all
source rows to a common real. The two tails start at row zero. -/
theorem separated_row (ad : AD M) (reader : MarkedReader M) {L : M.obj}
    (g : GraphOn M L (Q M) (space M (Q M)))
    (inj : ∀ x y, M.mem x (Q M) → M.mem y (Q M) → read M L x = read M L y → x = y) :
    ∃ F, ∃ j : N M, (∀ x, M.mem x (cantor M) → M.mem (pickedRow M F x) (cantor M)) ∧
      ∀ x y, M.mem x (cantor M) → M.mem y (cantor M) →
        (RawAt M L (pickedRow M F x) j = RawAt M L (pickedRow M F y) j ↔ E0 M x y) ∧
        ∀ k, k < j → RawAt M L (pickedRow M F x) k = RawAt M L (pickedRow M F y) k := by
  obtain ⟨r,j,hr,d,e⟩ := pair_base ad g inj
  obtain ⟨F,h⟩ := reader _ (constant_over hr) (fun k => by
    rw [arr,seq_read (constant_spec M r) k]; exact d)
  have mem (x) (hx : M.mem x (cantor M)) := h.1.2 _ (constant_over hx)
  have inC (x) (hx : M.mem x (cantor M)) : M.mem (pickedRow M F x) (cantor M) :=
    ((space_spec _ _ _).mp (mem _ hx)).2 0
  refine ⟨F,j,inC,?_⟩
  intro x y hx hy
  obtain ⟨red,_,pass⟩ := h.2 _ _ (constant_over hx) (constant_over hy)
  by_cases a : E0 M x y
  · have c : cls M (pickedRow M F x) = cls M (pickedRow M F y) :=
      (cls_eq (inC _ hy)).mpr ((red.mpr (constantClass a)) 0)
    unfold RawAt
    rw [c]
    exact ⟨iff_of_true rfl a,fun _ _ => rfl⟩
  have p := pass 0 (splits0 a)
  rw [splice0 (mem _ hx) (mem _ hy),pass_iff] at p
  obtain ⟨z,hz,t,l,u⟩ := p
  rw [arr,seq_read (constant_spec M r)] at t
  obtain ⟨n,b⟩ := e z hz t
  unfold pickedRow
  rw [l,u]
  exact ⟨iff_of_false n a,fun k hk => Classical.byContradiction (b k hk)⟩

theorem pair_range (ad : AD M) (reader : MarkedReader M) {L H i B : M.obj}
    (ig : GraphOn M i (Q M) B)
    (g : GraphOn M L (Q M) (space M (Q M)))
    (inj : ∀ x y, M.mem x (Q M) → M.mem y (Q M) → read M L x = read M L y → x = y)
    (e : ∀ q, M.mem q (Q M) → read M L q = read M H (read M i q)) :
    ∃ D R, ∃ j : N M, M.sub D B ∧ Full M (Q M) R ∧
      (∀ x y, M.mem x D → M.mem y D → ∀ k, k < j → coord M H x k = coord M H y k) ∧
      ∀ q, M.mem q R → ∃ x, M.mem x D ∧ coord M H x j = q := by
  obtain ⟨F,j,h,r⟩ := separated_row ad reader g inj
  have q (x) (hx : M.mem x (cantor M)) := (Q_spec M _).mpr ⟨_,h x hx,rfl⟩
  obtain ⟨R,s,ran⟩ := quotient_image (clsV (V.root M))
    (((V.const L).rd (clsV (pickedV F (V.root M)))).rd (V.const j.v))
    (Q_spec M) (fun x hx => ((space_spec _ _ _).mp (g.2 _ (q x hx))).2 j)
    (fun x y hx hy => (r x y hx hy).1.trans (cls_eq hy).symm)
  obtain ⟨D,b⟩ := replace (cantor M) ((V.const i).rd (clsV (pickedV F (V.root M))))
  refine ⟨D,R,j,?_,s,?_,?_⟩
  · intro t ht
    obtain ⟨x,hx,rfl⟩ := (b _).mp ht
    exact ig.2 _ (q x hx)
  · intro a c ha hc k hk
    obtain ⟨x,hx,rfl⟩ := (b _).mp ha
    obtain ⟨y,hy,rfl⟩ := (b _).mp hc
    unfold coord
    rw [← e _ (q _ hx),← e _ (q _ hy)]
    exact (r _ _ hx hy).2 k hk
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := (ran _).mp ha
    refine ⟨_,(b _).mpr ⟨x,hx,rfl⟩,?_⟩
    unfold coord
    rw [e _ (q _ hx)]

theorem x3_from_reader (ad : AD M) (reader : MarkedReader M) {J : M.obj}
    (hj : FixedJ M (Q M) J) : ∃ F, FixedJ M (X3 M) F := by
  obtain ⟨H,h,eh⟩ := coordinate_bijection M ad
  obtain ⟨_,G,_,hg,_⟩ := quotient_surjections M
  obtain ⟨F,f,_,sel⟩ := selector H hj hg
  refine ⟨F,f,?_⟩
  intro B b
  obtain ⟨i,K,L,ig,inj,t,k,lg,a,_⟩ := full_injection M ad B b.1 b.2
  have linj (x y) (hx : M.mem x (Q M)) (hy : M.mem y (Q M))
      (e : read M L x = read M L y) : x = y := by
    rw [a _ hx,a _ hy] at e
    exact inj _ _ hx hy (bij_inj t (b.1 _ (ig.2 _ hx)) (b.1 _ (ig.2 _ hy)) e)
  have same (x) (hx : M.mem x (Q M)) : read M L x = read M H (read M i x) :=
    (a _ hx).trans (sameCoord t k h eh (b.1 _ (ig.2 _ hx)))
  obtain ⟨D,R,j,s,u,v,p⟩ := pair_range ad reader ig lg linj same
  exact sel B D R j b.1 s u v p

end IU641.FO
