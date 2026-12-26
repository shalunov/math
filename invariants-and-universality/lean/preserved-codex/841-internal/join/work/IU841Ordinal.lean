import IU841FairModel
import IU841Tapes842
import IU822Arithmetic

open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU822Internal
theorem zero822 (h : d.ZF) : zero d.z :=
  fun x hx => (h.empty x).mp ((memDef _ _).mp hx)

theorem succ822 (x y : M) : succ x y ↔ sc x y := by
  unfold succ
  simp only [memDef]
  rfl

theorem omega822 (h : d.ZF) : omega d.w := by
  have hi : ∀ x, inductiveSet x ↔ d.indSet x := by
    intro x
    unfold inductiveSet
    simp only [memDef,succ822]
    constructor
    · rintro ⟨⟨e,he,hx⟩,hsc⟩
      exact ⟨zf_zero_unique (zf822 h) he (zero822 h) ▸ hx,hsc⟩
    · exact fun hx => ⟨⟨d.z,zero822 h,hx.1⟩,hx.2⟩
  refine ⟨(hi _).mpr h.inductiveNat,fun a ha x hx => ?_⟩
  exact (memDef _ _).mpr (h.leastNat _ ((hi a).mp ha) x ((memDef _ _).mp hx))

theorem nat822 (h : d.ZF) (x : M) : nat x ↔ d.N x :=
  ((omega822 h).mem_iff x).symm.trans (memDef x _)

theorem natSub (h : d.ZF) {x : M} (hx : d.N x) : IU841.sub x d.w :=
  fun i hi => (nat822 h _).mp (nat.mem_nat (zf822 h) ((nat822 h _).mpr hx)
    i ((memDef _ _).mpr hi))

theorem nextN (h : d.ZF) {i j : M} (hi : d.N i) (hs : sc i j) : d.N j :=
  (nat822 h _).mp (nat.succ (zf822 h) ((nat822 h _).mpr hi) ((succ822 _ _).mpr hs))

theorem bit822 (h : d.ZF) : isTwo d.b := by
  intro x
  rw [memDef,bit h x]
  constructor
  · rintro (rfl|rfl)
    · exact .inl (zero822 h)
    · exact .inr ⟨_,zero822 h,(succ822 _ _).mpr h.one⟩
  · rintro (hx|⟨e,he,hs⟩)
    · exact .inl (zf_zero_unique (zf822 h) hx (zero822 h))
    · obtain rfl := zf_zero_unique (zf822 h) he (zero822 h)
      exact .inr (h.unique ((succ822 _ _).mp hs) h.one)

theorem binary822 (h : d.Inputs K) (x : M) : binary x ↔ E x d.C := by
  constructor
  · rintro ⟨w,t,hw,ht,hf⟩
    have ew := zf_omega_unique (zf822 h.zf) hw (omega822 h.zf)
    have et := h.zf.ext t d.b fun i => (memDef _ _).symm.trans ((ht i).trans
      (((bit822 h.zf i).symm).trans (memDef _ _)))
    subst w t
    exact (h.cantor x).mpr ((graph822 _ _ _).mp hf)
  · exact fun hx => ⟨_,_,omega822 h.zf,bit822 h.zf,(graph822 _ _ _).mpr ((h.cantor _).mp hx)⟩

theorem baire822 (h : d.ZF) (x : M) : baire x ↔ fn d.N d.N x := by
  constructor
  · rintro ⟨w,hw,hf⟩
    obtain rfl := zf_omega_unique (zf822 h) hw (omega822 h)
    exact (graph822 _ _ _).mp hf
  · exact fun hx => ⟨_,omega822 h,(graph822 _ _ _).mpr hx⟩

theorem hist822 (h : d.ZF) (x i : M) : history x i ↔ d.N i ∧ fn (el i) d.N x := by
  constructor
  · rintro ⟨w,hw,hi,hf⟩
    obtain rfl := zf_omega_unique (zf822 h) hw (omega822 h)
    exact ⟨(memDef _ _).mp hi,(graph822 _ _ _).mp hf⟩
  · exact fun hx => ⟨_,omega822 h,(memDef _ _).mpr hx.1,(graph822 _ _ _).mpr hx.2⟩

theorem add822 (h : d.ZF) (x y z : M) : add x y z ↔ d.na x y z := by
  unfold add
  simp only [memDef,graph822,app822,succ822]
  constructor
  · rintro ⟨w,n,e,f,hw,hx,hy,hz,hn,he,hf,h0,hyz,hs⟩
    obtain rfl := zf_omega_unique (zf822 h) hw (omega822 h)
    obtain rfl := zf_zero_unique (zf822 h) he (zero822 h)
    refine ⟨hx,hy,hz,n,f,hn,hf,h0,hyz,?_⟩
    intro i j a b hi sj fa fb
    obtain ⟨k,u,v,sk,fu,fv,s⟩ := hs i hi
    obtain rfl := h.unique sk sj
    obtain rfl := apUnique hf fu fa
    obtain rfl := apUnique hf fv fb
    exact s
  · rintro ⟨hx,hy,hz,n,f,hn,hf,h0,hyz,hs⟩
    refine ⟨_,n,_,f,omega822 h,hx,hy,hz,hn,zero822 h,hf,h0,hyz,?_⟩
    intro i hi
    obtain ⟨a,⟨_,fa⟩,_⟩ := hf.2 i ((hn i).mpr (.inl hi))
    obtain ⟨j,sj,_⟩ := h.inductiveNat.2 i (natSub h hy i hi)
    have hj : E j n := by
      have cut : ∀ j, d.N j → ∀ i, E i j → ∀ k, sc i k → E k j ∨ k = j := by
        apply h.natInd (fun j => ∀ i, E i j → ∀ k, sc i k → E k j ∨ k = j)
        · change Form.P (fun v : Fin 1 → M => ∀ i, E i (v 0) →
            ∀ k, sc i k → E k (v 0) ∨ k = v 0)
          apply Form.all
          apply Form.imp (Form.mem (Form.varAt _) (Form.varAt _))
          apply Form.all
          exact Form.imp (Form.scDef (Form.varAt _) (Form.varAt _))
            (Form.either (Form.mem (Form.varAt _) (Form.varAt _))
              (Form.equal (Form.varAt _) (Form.varAt _)))
        · exact fun _ a => ((h.empty _).mp a).elim
        · intro l m _ sm ih x ex k sk
          rcases (sm x).mp ex with e | rfl
          · exact .inl ((sm k).mpr (ih x e k sk))
          · exact .inr (h.unique sk sm)
      exact (hn j).mpr (cut _ hy _ hi _ sj)
    obtain ⟨b,⟨_,fb⟩,_⟩ := hf.2 j hj
    exact ⟨j,a,b,sj,fa,fb,hs i j a b hi sj fa fb⟩

theorem addUnique (h : d.ZF) {x y z t : M} (ha : d.na x y z) (hb : d.na x y t) : z = t :=
  zf_add_unique (zf822 h) ((add822 h _ _ _).mpr ha) ((add822 h _ _ _).mpr hb)

theorem addExists (h : d.ZF) {x y : M} (hx : d.N x) (hy : d.N y) : ∃ z, d.na x y z := by
  obtain ⟨z,hz⟩ := zf_add (zf822 h) ((nat822 h _).mpr hx) ((nat822 h _).mpr hy)
  exact ⟨z,(add822 h _ _ _).mp hz⟩

theorem addZero (h : d.ZF) {x : M} (hx : d.N x) : d.na x d.z x :=
  (add822 h _ _ _).mp (zf_add_zero (zf822 h) ((nat822 h _).mpr hx) (zero822 h))

theorem addSucc (h : d.ZF) {x y z i j : M} (ha : d.na x y z)
    (si : sc y i) (sj : sc z j) : d.na x i j :=
  (add822 h _ _ _).mp (zf_add_succ (zf822 h) ((add822 h _ _ _).mpr ha)
    ((succ822 _ _).mpr si) ((succ822 _ _).mpr sj))

end IU841.Link
