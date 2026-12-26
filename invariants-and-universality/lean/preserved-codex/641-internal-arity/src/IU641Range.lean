import IU641Selector
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}


/-- The induced graph and the entire image set are constructed by
replacement on raw inputs. There is no transversal of either quotient. -/
theorem quotient_image {D X : M.obj} {c f : M.obj → M.obj}
    (cv : V (base M) c) (fv : V (base M) f)
    (pr : ∀ q, M.mem q X ↔ ∃ x, M.mem x D ∧ q = c x)
    (into : ∀ x, M.mem x D → M.mem (f x) X)
    (red : ∀ x y, M.mem x D → M.mem y D → (f x = f y ↔ c x = c y)) :
    ∃ R, Full M X R ∧ ∀ q, M.mem q R ↔ ∃ x, M.mem x D ∧ q = f x := by
  obtain ⟨R,r⟩ := replace D fv
  obtain ⟨G,g⟩ := replace D (cv.ord fv)
  have graph (x) (hx : M.mem x D) : M.atPair G (c x) (f x) := (g _).mpr ⟨x,hx,rfl⟩
  refine ⟨R,⟨?_,G,?_,?_,?_⟩,r⟩
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (r _).mp hz
    exact into _ hx
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := (g _).mp hz
    exact ⟨_,_,rfl,(pr _).mpr ⟨x,hx,rfl⟩,(r _).mpr ⟨x,hx,rfl⟩⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := (pr _).mp ha
    refine ⟨_,graph _ hx,?_⟩
    intro u hu
    obtain ⟨y,hy,e⟩ := (g _).mp hu
    obtain ⟨l,t⟩ := op_inj (M:=M) e
    exact t.trans ((red x y hx hy).mpr l).symm
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := (r _).mp hb
    refine ⟨_,graph _ hx,?_⟩
    intro u hu
    obtain ⟨y,hy,e⟩ := (g _).mp hu
    obtain ⟨l,t⟩ := op_inj (M:=M) e
    exact l.trans ((red x y hx hy).mp t).symm

def RawAt (M : Model.{u}) (L x : M.obj) (j : N M) :=
  coord M L (cls M x) j

/-- A lift restricted to U. R is the raw map from the HKL alternative,
landing in U and reducing E₀ to the pullback. The image of this reduction
alone gives a full subrange, so no appeal to choice or CSB is needed. -/
theorem full_subrange {U L lift R : M.obj} {j : N M}
    (sub : M.sub U (cantor M))
    (h : GraphOn M lift U (cantor M))
    (eq : ∀ x, M.mem x U → cls M (read M lift x) = RawAt M L x j)
    (hr : GraphOn M R (cantor M) U)
    (red : ∀ x y, M.mem x (cantor M) → M.mem y (cantor M) →
      (E0 M (read M lift (read M R x)) (read M lift (read M R y)) ↔ E0 M x y)) :
    ∃ S, Full M (Q M) S ∧ ∀ q, M.mem q S → ∃ x,
      M.mem x U ∧ M.mem (cls M x) (Q M) ∧ RawAt M L x j = q := by
  obtain ⟨S,s,all⟩ := quotient_image (clsV (V.root M))
    (clsV ((V.const lift).rd ((V.const R).rd (V.root M)))) (Q_spec M)
    (fun x hx => (Q_spec M _).mpr ⟨_,h.2 _ (hr.2 x hx),rfl⟩)
    (fun x y hx hy => (cls_eq (h.2 _ (hr.2 y hy))).trans
      ((red _ _ hx hy).trans (cls_eq hy).symm))
  refine ⟨S,s,?_⟩
  intro q hq
  obtain ⟨x,hx,rfl⟩ := (all _).mp hq
  exact ⟨_,hr.2 x hx,(Q_spec M _).mpr ⟨_,sub _ (hr.2 x hx),rfl⟩,(eq _ (hr.2 x hx)).symm⟩

/-- Natural coordinate graphs agree even if obtained from different
existence proofs. -/
theorem sameCoord {H K : M.obj}
    (h : Bijection M H (X3 M) (space M (Q M)))
    (eh : ∀ x, M.mem x (grid M) → M.atPair H (cls3 M x) (vector M x))
    (k : Bijection M K (X3 M) (space M (Q M)))
    (ek : ∀ x, M.mem x (grid M) → M.atPair K (cls3 M x) (vector M x))
    {x : M.obj} (hx : M.mem x (X3 M)) : read M H x = read M K x := by
  obtain ⟨a,ha,rfl⟩ := (X3_spec M _).mp hx
  obtain ⟨_,_,u⟩ := h.2.1 _ hx
  obtain ⟨_,_,v⟩ := k.2.1 _ hx
  exact ((u _ (bij_val h hx).2).trans (u _ (eh _ ha)).symm).trans
    ((v _ (ek _ ha)).trans (v _ (bij_val k hx).2).symm)

theorem hkl_colors {F H i L B U lift R J G : M.obj} {j : N M}
    (hj : FixedJ M (Q M) J) (hg : OntoGraph M G (Q M) (X3 M))
    (ef : ∀ T, Three M (X3 M) T → read M F T = choice3 M H J G T)
    (b : M.sub B (X3 M)) (ig : GraphOn M i (Q M) B)
    (el : ∀ q, M.mem q (Q M) → read M L q = read M H (read M i q))
    (sub : M.sub U (cantor M)) (h : GraphOn M lift U (cantor M))
    (eq : ∀ x, M.mem x U → cls M (read M lift x) = RawAt M L x j)
    (head : ∀ x y, M.mem x U → M.mem y U → ∀ k, k < j → RawAt M L x k = RawAt M L y k)
    (hr : GraphOn M R (cantor M) U)
    (red : ∀ x y, M.mem x (cantor M) → M.mem y (cantor M) →
      (E0 M (read M lift (read M R x)) (read M lift (read M R y)) ↔ E0 M x y)) :
    Colors M (X3 M) F B := by
  obtain ⟨S,s,r⟩ := full_subrange sub h eq hr red
  obtain ⟨D,d⟩ := replace U ((V.const i).rd (clsV (V.root M)))
  have qx (x) (hx : M.mem x U) := (Q_spec M _).mpr ⟨x,sub _ hx,rfl⟩
  have ds : M.sub D B := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := (d _).mp hz
    exact ig.2 _ (qx _ hx)
  have ce (x) (hx : M.mem x U) (k : N M) :
      coord M H (read M i (cls M x)) k = RawAt M L x k := by
    unfold RawAt coord
    rw [el _ (qx x hx)]
  obtain ⟨F',_,ef',e⟩ := selector H hj hg
  have co : Colors M (X3 M) F' B := by
    apply e B D S j b ds s
    · intro a c ha hc k hk
      obtain ⟨x,hx,rfl⟩ := (d _).mp ha
      obtain ⟨y,hy,rfl⟩ := (d _).mp hc
      exact (ce x hx k).trans ((head x y hx hy k hk).trans (ce y hy k).symm)
    · intro q hq
      obtain ⟨x,hx,_,rfl⟩ := r q hq
      exact ⟨_,(d _).mpr ⟨_,hx,rfl⟩,ce _ hx j⟩
  intro y hy
  obtain ⟨T,ht,et⟩ := co _ hy
  exact ⟨_,ht,(ef T (ht.mono b)).trans ((ef' T (ht.mono b)).symm.trans et)⟩

end IU641.FO
