import IU13BProjOpen

/-! Locality of hits in all four coordinates. Real parameters can be
decoded simultaneously by one function of the given model. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {d R r x y a b n s t p q z X Y P Q : M.obj}

variable {x' y' a' b' T U : M.obj}

theorem prefix_lift (ma : M.Map a M.omega M.omega) (ma' : M.Map a' M.omega M.omega)
    (mp : M.Map p n M.omega) (u : M.sub p a) (e : extendsAt M n a a') :
    M.sub p a' := by
  intro w h
  obtain ⟨i,hi,rfl⟩ := mp.1 _ h
  have k := u _ (mp.2 _ hi).2
  rw [← map_at ma k,e _ hi]
  exact (ma'.2 _ (pair_domain ma k).1).2

theorem hit_open (ma : M.Map a M.omega M.omega) (mb : M.Map b M.omega M.omega)
    (h : Hit M M.omega d r x y a b) :
    ∃ n, M.mem n M.omega ∧ ∀ x' y' a' b', M.Map a' M.omega M.omega →
      M.Map b' M.omega M.omega → same M n x x' → same M n y y' →
      extendsAt M n a a' → extendsAt M n b b' → Hit M M.omega d r x' y' a' b' := by
  obtain ⟨n,s,t,p,q,z,j,u,⟨hx,hy,pa,qb⟩,k,l⟩ := h
  refine ⟨n,u.1,?_⟩
  intro x' y' a' b' ma' mb' sx sy ea eb
  exact ⟨n,s,t,p,q,z,j,u,⟨fun _ hi => (sx _ hi).symm.trans (hx _ hi),
    fun _ hi => (sy _ hi).symm.trans (hy _ hi),prefix_lift ma ma' u.2.2.2.1 pa ea,
    prefix_lift mb mb' u.2.2.2.2.1 qb eb⟩,k,l⟩

def ReadPacket (M : ZFCModel.{u}) (o d r z : M.obj) :=
  ∃ x y a b u v, u = M.ordered x y ∧ v = M.ordered a b ∧ z = M.ordered u v ∧
    Hit M o d r x y a b

theorem dReadPacket (M : ZFCModel.{u}) (o d r z : Nat) :
    M.D (fun t => ReadPacket M (t o) (t d) (t r) (t z)) := by
  unfold ReadPacket
  repeat first | apply dHit | apply D.orderedEq | apply D.some | apply D.both

theorem read_packet :
    ReadPacket M M.omega d r (M.ordered (M.ordered x y) (M.ordered a b)) ↔
      Hit M M.omega d r x y a b := by
  constructor
  · rintro ⟨_,_,_,_,_,_,rfl,rfl,e,h⟩
    obtain ⟨f,g⟩ := ordered_inj (M := M) e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) f
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) g
    exact h
  · exact fun h => ⟨_,_,_,_,_,_,rfl,rfl,rfl,h⟩

theorem decode_table (M : ZFCModel.{u}) (d T : M.obj) :
    ∃ U, M.Map U (M.power M.omega) (M.power T) ∧
      ∀ r, real M r → ∀ z, M.mem z (M.app U r) ↔ M.mem z T ∧ ReadPacket M M.omega d r z := by
  obtain ⟨S,h⟩ := M.relate (M.power M.omega) (M.power T) (push T (push M.omega (M.env d)))
    (fun t => ∀ z, M.mem z (t 1) ↔ M.mem z (t 2) ∧ ReadPacket M (t 3) (t 4) (t 0) z)
    (by repeat first | apply dReadPacket | apply D.atom | apply D.iff | apply D.both | apply D.every)
  change M.Rel (M.power M.omega) (M.power T) S (fun r R => ∀ z,
    M.mem z R ↔ M.mem z T ∧ ReadPacket M M.omega d r z) at h
  refine select h ?_
  intro r _
  obtain ⟨R,w⟩ := M.cut T (push M.omega (push d (M.env r)))
    (fun t => ReadPacket M (t 1) (t 2) (t 3) (t 0)) (by apply dReadPacket)
  exact ⟨R,(M.laws.power_spec _ _).mpr (fun _ e => ((w _).mp e).1),w⟩

theorem simultaneous_open (m : Numbering M d)
    (hp : M.Product (M.power M.omega) (M.power M.omega) P)
    (hY : Baire M Y) (hq : M.Product Y Y Q) (ht : M.Product P Q T) :
    ∃ U, M.Map U (M.power M.omega) (M.power T) ∧
      (∀ r, real M r → ∀ x y a b, real M x → real M y →
        M.Map a M.omega M.omega → M.Map b M.omega M.omega →
          (matrix M (M.app U r) x y a b ↔ Hit M M.omega d r x y a b)) ∧
      ∀ R, M.sub R T ∧ OpenMatrix M R ↔ ∃ r, real M r ∧ M.app U r = R := by
  obtain ⟨U,mu,e⟩ := decode_table M d T
  have val (r) (hr : real M r) (x y a b) (hx : real M x) (hy : real M y)
      (ma : M.Map a M.omega M.omega) (mb : M.Map b M.omega M.omega) :
      matrix M (M.app U r) x y a b ↔ Hit M M.omega d r x y a b := by
    have t := (ht _).mpr ⟨_,_,(hp _).mpr ⟨x,y,hx,hy,rfl⟩,
      (hq _).mpr ⟨a,b,(hY _).mpr ma,(hY _).mpr mb,rfl⟩,rfl⟩
    exact (e _ hr _).trans ((and_iff_right t).trans read_packet)
  refine ⟨U,mu,val,?_⟩
  intro R
  constructor
  · rintro ⟨sub,o⟩
    obtain ⟨r,hr,w⟩ := open_code m o
    refine ⟨r,hr,M.laws.ext _ _ ?_⟩
    intro z
    by_cases t : M.mem z T
    · obtain ⟨_,_,h,k,rfl⟩ := (ht _).mp t
      obtain ⟨x,y,hx,hy,rfl⟩ := (hp _).mp h
      obtain ⟨a,b,ha,hb,rfl⟩ := (hq _).mp k
      have ma := (hY _).mp ha
      have mb := (hY _).mp hb
      exact (val r hr _ _ _ _ hx hy ma mb).trans (w _ _ _ _ hx hy ma mb).symm
    exact ⟨fun g => (t (((e _ hr _).mp g).1)).elim,fun g => (t (sub _ g)).elim⟩
  · rintro ⟨r,hr,rfl⟩
    refine ⟨fun _ g => ((e _ hr _).mp g).1,?_⟩
    intro x y a b hx hy ma mb h
    obtain ⟨n,hn,k⟩ := hit_open ma mb ((val r hr _ _ _ _ hx hy ma mb).mp h)
    refine ⟨n,hn,?_⟩
    intro x' y' a' b' hx' hy' ma' mb' sx sy ea eb
    exact (val r hr _ _ _ _ hx' hy' ma' mb').mpr (k _ _ _ _ ma' mb' sx sy ea eb)

end IU13B.ModelBT.Wadge.Projective
