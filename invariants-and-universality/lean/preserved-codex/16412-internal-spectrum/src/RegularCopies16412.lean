import FreeActions16412

/-! Realize K copies of the left regular action of each internal
countable subgroup. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {G P : GroupCode M} {A D f : M.obj}

def Shift (N : ZFCModel.{u}) (f m x u v : N.obj) :=
  ∃ a t b, MulAt N f a t u ∧ MulAt N m x a b ∧ MulAt N f b t v

theorem dShift (N : ZFCModel.{u}) (f m x u v : Nat) :
    N.D (fun s => Shift N (s f) (s m) (s x) (s u) (s v)) := by
  unfold Shift
  repeat' first | apply dMul | apply D.both | apply D.some

theorem regular_action (s : Symmetric P) (ha : G.subgroup A) (hc : M.AtMost A M.omega) :
    ∃ r, Action G P A r := by
  obtain ⟨T,hT⟩ := M.cartesian A M.K
  obtain ⟨f,hf,fi,fo⟩ := copies (G := G) ha hc hT
  let u := M.productAt f
  have coords (z) (hz : M.mem z M.K) : ∃ a t, M.mem a A ∧ M.mem t M.K ∧ u a t = z := by
    obtain ⟨d,hd,h⟩ := fo _ hz
    obtain ⟨a,t,hit,ht,rfl⟩ := (hT _).mp hd
    exact ⟨a,t,hit,ht,h⟩
  have pair {a t} (h : M.mem a A) (ht : M.mem t M.K) : MulAt M f a t (u a t) :=
    ⟨_,rfl,(hf.2 _ ((hT _).mpr ⟨_,_,h,ht,rfl⟩)).2⟩
  have mem {a t} (h : M.mem a A) (ht : M.mem t M.K) : M.mem (u a t) M.K :=
    (hf.2 _ ((hT _).mpr ⟨_,_,h,ht,rfl⟩)).1
  have uniq {a t b w z} (h : MulAt M f a t z) (e : MulAt M f b w z) : a = b ∧ t = w :=
    ordered_inj (M := M) (fi _ _ (pair_domain hf (at_mul h)).1 (pair_domain hf (at_mul e)).1
      ((map_at hf (at_mul h)).trans (map_at hf (at_mul e)).symm))
  have val {x a t v} (h : M.mem a A) (ht : M.mem t M.K) (e : Shift M f G.mul x (u a t) v) :
      v = u (G.prod x a) t := by
    obtain ⟨i,j,b,p,q,r⟩ := e
    obtain ⟨rfl,rfl⟩ := uniq (pair h ht) p
    rw [prod_unique G q]
    exact (value_mul (M := M) hf r).symm
  have ex (x) (hx : M.mem x A) : ∃ g, M.mem g P.carrier ∧
      ∀ z, M.mem z M.K → Shift M f G.mul x z (M.app g z) := by
    obtain ⟨p,hp⟩ := M.relate M.K M.K (push f (push G.mul (M.env x)))
      (fun v => Shift M (v 2) (v 3) (v 4) (v 0) (v 1)) (by apply dShift)
    change M.Rel M.K M.K p (Shift M f G.mul x) at hp
    obtain ⟨g,hg,he⟩ := select hp (by
      intro z hz
      obtain ⟨a,t,h,ht,rfl⟩ := coords _ hz
      have c := ha.2.2.2 _ _ hx h
      exact ⟨_,mem c ht,_,_,_,pair h ht,prod_graph G (ha.1 _ hx) (ha.1 _ h),pair c ht⟩)
    refine ⟨g,(s.perms _).mpr ⟨hg,?_,?_⟩,he⟩
    · intro z w hz hw e
      obtain ⟨a,t,h,ht,rfl⟩ := coords _ hz
      obtain ⟨b,v,k,hv,rfl⟩ := coords _ hw
      rw [val h ht (he _ hz),val k hv (he _ hw)] at e
      have hm : MulAt M f (G.prod x a) t (u (G.prod x b) v) :=
        e ▸ pair (ha.2.2.2 _ _ hx h) ht
      obtain ⟨eq,rfl⟩ := uniq hm (pair (ha.2.2.2 _ _ hx k) hv)
      obtain rfl := cancel_left G (ha.1 _ h) (ha.1 _ k) (ha.1 _ hx) eq
      rfl
    · intro z hz
      obtain ⟨a,t,h,ht,rfl⟩ := coords _ hz
      have b := ha.2.2.2 _ _ (ha.2.2.1 _ hx) h
      refine ⟨_,mem b ht,?_⟩
      rw [val b ht (he _ (mem b ht))]
      unfold GroupCode.prod GroupCode.inverse
      rw [← G.assoc _ _ _ (ha.1 _ hx) (G.unary.2 _ (ha.1 _ hx)).1 (ha.1 _ h),
        (G.inv_law _ (ha.1 _ hx)).2,(G.unit_law _ (ha.1 _ h)).1]
  obtain ⟨c,hc'⟩ := M.relate A P.carrier (push M.K (push f (M.env G.mul)))
    (fun t => ∀ z, M.mem z (t 2) → ∃ w, M.atPair (t 1) z w ∧
      Shift M (t 3) (t 4) (t 0) z w)
    (by repeat' first | apply dShift | apply D.atom | apply D.atPair | apply D.both | apply D.imp | apply D.every | apply D.some)
  obtain ⟨r,hr,p⟩ := select hc' fun x hx => by
    obtain ⟨g,hg,e⟩ := ex _ hx
    exact ⟨g,hg,fun _ hz => ⟨_,((s.perms _).mp hg).entry hz,e _ hz⟩⟩
  have act {x a t} (hx : M.mem x A) (h : M.mem a A) (ht : M.mem t M.K) :
      M.app (M.app r x) (u a t) = u (G.prod x a) t := by
    obtain ⟨w,q,e⟩ := p _ hx _ (mem h ht)
    exact (map_at ((s.perms _).mp (hr.2 _ hx).1).map q).trans (val h ht e)
  have ext {a b} (ha' : M.mem a P.carrier) (hb : M.mem b P.carrier) :=
    M.map_ext ((s.perms _).mp ha').map ((s.perms _).mp hb).map
  refine ⟨r,ha,hr,?_,?_,?_⟩
  · apply ext (hr.2 _ ha.2.1).1 P.unit_mem
    intro z hz
    obtain ⟨a,t,h,ht,rfl⟩ := coords _ hz
    rw [act ha.2.1 h ht,s.unit _ hz]
    exact congrArg (fun q => u q t) (G.unit_law _ (ha.1 _ h)).1
  · intro x y hx hy
    apply ext (hr.2 _ (ha.2.2.2 _ _ hx hy)).1 (prod_mem P (hr.2 _ hx).1 (hr.2 _ hy).1)
    intro z hz
    obtain ⟨a,t,h,ht,rfl⟩ := coords _ hz
    rw [s.comp _ _ _ (hr.2 _ hx).1 (hr.2 _ hy).1 hz,
      act (ha.2.2.2 _ _ hx hy) h ht,act hy h ht,act hx (ha.2.2.2 _ _ hy h) ht]
    exact congrArg (fun q => u q t) (G.assoc _ _ _ (ha.1 _ hx) (ha.1 _ hy) (ha.1 _ h))
  · intro x y z hx hy hz e
    obtain ⟨a,t,h,ht,rfl⟩ := coords _ hz
    rw [act hx h ht,act hy h ht] at e
    have hm : MulAt M f (G.prod x a) t (u (G.prod y a) t) :=
      e ▸ pair (ha.2.2.2 _ _ hx h) ht
    exact cancel_right G (ha.1 _ hx) (ha.1 _ hy) (ha.1 _ h)
      (uniq hm (pair (ha.2.2.2 _ _ hy h) ht)).1

end IU16410.Spectrum
