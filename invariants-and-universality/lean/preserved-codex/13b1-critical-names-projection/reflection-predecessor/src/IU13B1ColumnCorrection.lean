import IU13B1ColumnReflect

/-! For countably many exceptional columns of the intermediate model,
a single real records their arguments and the *actual* section codes.
An occupancy lane also handles empty families and empty argument sets. -/
namespace IU16410.ZFCModel.Columns13B1
open IU16410.ZFCModel
universe u
variable {E : ZFCModel.{u}}
variable {I w S B f i k n : E.obj}

def slot (E : ZFCModel.{u}) (w i k n : E.obj) :=
  E.app w (E.ordered (E.app w (E.ordered i k)) n)

def slotGraph (E : ZFCModel.{u}) (w i k n t : E.obj) :=
  ∃ p u v, p = E.ordered i k ∧ E.atPair w p u ∧ v = E.ordered u n ∧ E.atPair w v t

theorem slot_graph (hI : E.Product E.omega E.omega I) (hw : E.Map w I E.omega)
    (hi : E.mem i E.omega) (hk : E.mem k E.omega) (hn : E.mem n E.omega) :
    E.mem (slot E w i k n) E.omega ∧ slotGraph E w i k n (slot E w i k n) := by
  have p := hw.2 _ ((hI _).mpr ⟨_,_,hi,hk,rfl⟩)
  have q := hw.2 _ ((hI _).mpr ⟨_,_,p.1,hn,rfl⟩)
  exact ⟨q.1,_,_,_,rfl,p.2,rfl,q.2⟩

theorem slot_unique {j l m : E.obj} (hI : E.Product E.omega E.omega I)
    (hw : E.Map w I E.omega) (inj : E.InjOn w I)
    (hi : E.mem i E.omega) (hk : E.mem k E.omega) (hn : E.mem n E.omega)
    (hj : E.mem j E.omega) (hl : E.mem l E.omega) (hm : E.mem m E.omega)
    (graph : slotGraph E w j l m (slot E w i k n)) : i = j ∧ k = l ∧ n = m := by
  obtain ⟨_,u,_,rfl,p,rfl,q⟩ := graph
  rw [← map_at hw p] at q
  have a := (hI _).mpr ⟨_,_,hi,hk,rfl⟩
  have b := (hI _).mpr ⟨_,_,hj,hl,rfl⟩
  have t := inj _ _ ((hI _).mpr ⟨_,_,(hw.2 _ a).1,hn,rfl⟩)
    ((hI _).mpr ⟨_,_,(hw.2 _ b).1,hm,rfl⟩) (map_at hw q).symm
  obtain ⟨u,v⟩ := ordered_inj (M := E) t
  obtain ⟨s,r⟩ := ordered_inj (M := E) (inj _ _ a b u)
  exact ⟨s,r,v⟩

def bitAt (E : ZFCModel.{u}) (f S z o t i k n : E.obj) :=
  ∃ x d, E.atPair f x i ∧ E.atPair S x d ∧
    (k = z ∨ (k = o ∧ E.mem n x) ∨ (k = t ∧ E.mem n d))

theorem pack_correction (hI : E.Product E.omega E.omega I)
    (hw : E.Map w I E.omega) (inj : E.InjOn w I) (f S : E.obj) :
    ∃ c, E.mem c (E.power E.omega) ∧ ∀ i k n,
      E.mem i E.omega → E.mem k E.omega → E.mem n E.omega →
        (E.mem (slot E w i k n) c ↔ bitAt E f S E.empty E.one E.two i k n) := by
  obtain ⟨c,h⟩ := E.cut E.omega
    (push E.omega (push w (push f (push S (push E.empty (push E.one (E.env E.two)))))))
    (fun s => ∃ i k n, E.mem i (s 1) ∧ E.mem k (s 1) ∧ E.mem n (s 1) ∧
      slotGraph E (s 2) i k n (s 0) ∧ bitAt E (s 3) (s 4) (s 5) (s 6) (s 7) i k n)
    (by unfold slotGraph bitAt; int16410)
  change ∀ v, E.mem v c ↔ E.mem v E.omega ∧ ∃ i k n, E.mem i E.omega ∧ E.mem k E.omega ∧
    E.mem n E.omega ∧ slotGraph E w i k n v ∧ bitAt E f S E.empty E.one E.two i k n at h
  refine ⟨c,(E.laws.power_spec _ _).mpr (fun _ t => ((h _).mp t).1),?_⟩
  intro i k n hi hk hn
  obtain ⟨m,q⟩ := slot_graph hI hw hi hk hn
  rw [h]
  constructor
  · rintro ⟨_,j,l,v,hj,hl,hv,p,t⟩
    obtain ⟨rfl,rfl,rfl⟩ := slot_unique hI hw inj hi hk hn hj hl hv p
    exact t
  · exact fun t => ⟨m,i,k,n,hi,hk,hn,q,t⟩

theorem bit_for {x : E.obj} (hf : E.Map f B E.omega) (inj : E.InjOn f B)
    (sub : E.sub B (E.power E.omega)) (hs : E.Map S (E.power E.omega) (E.power E.omega))
    (px : E.atPair f x i) (k n) :
    bitAt E f S E.empty E.one E.two i k n ↔
      k = E.empty ∨ (k = E.one ∧ E.mem n x) ∨ (k = E.two ∧ E.mem n (E.app S x)) := by
  have h := (pair_domain hf px).1
  constructor
  · rintro ⟨y,d,q,t,u⟩
    have p := inj _ _ h (pair_domain hf q).1 ((map_at hf px).trans (map_at hf q).symm)
    subst y
    rw [map_at hs t]
    exact u
  · exact fun p => ⟨x,_,px,(hs.2 _ (sub _ h)).2,p⟩

def lookup (E : ZFCModel.{u}) (w c x d : E.obj) :=
  ∃ i, E.mem i E.omega ∧ E.mem (slot E w i E.empty E.empty) c ∧
    (∀ n, E.mem n E.omega → (E.mem (slot E w i E.one n) c ↔ E.mem n x)) ∧
    (∀ n, E.mem n E.omega → (E.mem (slot E w i E.two n) c ↔ E.mem n d))

theorem correction_real (hI : E.Product E.omega E.omega I)
    (hw : E.Map w I E.omega) (inj : E.InjOn w I)
    (sub : E.sub B (E.power E.omega)) (sm : E.AtMost B E.omega)
    (hs : E.Map S (E.power E.omega) (E.power E.omega)) :
    ∃ c, E.mem c (E.power E.omega) ∧
      ∀ x d, E.mem x (E.power E.omega) → E.mem d (E.power E.omega) →
        (lookup E w c x d ↔ E.mem x B ∧ E.app S x = d) := by
  obtain ⟨f,hf,fi⟩ := sm
  obtain ⟨c,hc,r⟩ := pack_correction hI hw inj f S
  have z := E.laws.infinity.1.1
  have o : E.mem E.one E.omega := E.laws.infinity.1.2 _ z
  have t : E.mem E.two E.omega := E.laws.infinity.1.2 _ o
  have neq : E.two ≠ E.one := fun h => E.succ_ne _ (E.succ_inj o z h)
  have at_x (i x) (p : E.atPair f x i) (n) (hn : E.mem n E.omega) :
      E.mem (slot E w i E.one n) c ↔ E.mem n x := by
    rw [r _ _ _ (pair_domain hf p).2 o hn,bit_for hf fi sub hs p]
    exact ⟨fun a => ((a.resolve_left (E.succ_ne _)).resolve_right
      (fun h => neq h.1.symm)).2,fun h => .inr (.inl ⟨rfl,h⟩)⟩
  have at_d (i x) (p : E.atPair f x i) (n) (hn : E.mem n E.omega) :
      E.mem (slot E w i E.two n) c ↔ E.mem n (E.app S x) := by
    rw [r _ _ _ (pair_domain hf p).2 t hn,bit_for hf fi sub hs p]
    exact ⟨fun a => ((a.resolve_left (E.succ_ne _)).resolve_left
      (fun h => neq h.1)).2,fun h => .inr (.inr ⟨rfl,h⟩)⟩
  have ext (x y : E.obj) (hx : E.mem x (E.power E.omega)) (hy : E.mem y (E.power E.omega))
      (e : ∀ n, E.mem n E.omega → (E.mem n x ↔ E.mem n y)) : x = y :=
    E.laws.ext x y (fun n => ⟨fun h => (e n ((E.laws.power_spec _ _).mp hx _ h)).mp h,
      fun h => (e n ((E.laws.power_spec _ _).mp hy _ h)).mpr h⟩)
  refine ⟨c,hc,?_⟩
  intro x d hx hd
  constructor
  · rintro ⟨i,hi,m,a,b⟩
    obtain ⟨y,_,p,_,_⟩ := (r _ _ _ hi z z).mp m
    have hy := (pair_domain hf p).1
    have eq := ext y x (sub _ hy) hx
      (fun n hn => (at_x _ _ p _ hn).symm.trans (a _ hn))
    subst y
    exact ⟨hy,ext _ _ (hs.2 _ hx).1 hd (fun n hn => (at_d _ _ p _ hn).symm.trans (b _ hn))⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨hi,p⟩ := hf.2 _ h
    exact ⟨_,hi,(r _ _ _ hi z z).mpr ((bit_for hf fi sub hs p _ _).mpr (.inl rfl)),
      at_x _ _ p,at_d _ _ p⟩

/-- Fix the pairing in E before choosing the exceptional set B. The real
then decodes precisely the assigned final codes on B, with no choice of
representative or of enumeration in the outer universe. -/
theorem final_correction {F : ZFCModel.{u}} (j : Bank13B2.Inclusion E F)
    {C : F.obj} (hs : E.Map S (E.power E.omega) (E.power E.omega))
    (agree : ∀ x, E.mem x (E.power E.omega) → j.j (E.app S x) = F.app C (j.j x)) :
    ∃ I w, E.Product E.omega E.omega I ∧ E.Map w I E.omega ∧ E.InjOn w I ∧
      ∀ B, E.sub B (E.power E.omega) → E.AtMost B E.omega →
        ∃ c, E.mem c (E.power E.omega) ∧
          ∀ x d, E.mem x (E.power E.omega) → E.mem d (E.power E.omega) →
            (lookup E w c x d ↔ E.mem x B ∧ F.app C (j.j x) = j.j d) := by
  obtain ⟨I,p⟩ := E.cartesian E.omega E.omega
  obtain ⟨w,m,i⟩ := E.omega_square p
  refine ⟨I,w,p,m,i,?_⟩
  intro B sub sm
  obtain ⟨c,hc,t⟩ := correction_real p m i sub sm hs
  refine ⟨c,hc,?_⟩
  intro x d hx hd
  rw [t x d hx hd,← agree _ hx]
  exact ⟨fun k => ⟨k.1,congrArg _ k.2⟩,fun k => ⟨k.1,j.inj _ _ k.2⟩⟩

end IU16410.ZFCModel.Columns13B1
