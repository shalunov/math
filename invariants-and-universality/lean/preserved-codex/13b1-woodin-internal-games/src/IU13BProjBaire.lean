import IU13BWordUpMaps
import IU13BGmSepGames
import IU13BLFits

/-! A natural-valued internal sequence coded by its graph on a fixed
injectively numbered square. The numbering stays total on the square
of the receiving model because the two internal omegas agree. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
variable {M E : ZFCModel.{0}} {h a r n i j P : M.obj}

def Pairing (M : ZFCModel.{0}) (h : M.obj) :=
  ∃ P, M.Product M.omega M.omega P ∧ M.Map h P M.omega ∧ M.InjOn h P

def BCode (M : ZFCModel.{0}) (h a r : M.obj) :=
  ∀ n, M.mem n r ↔ ∃ i j, M.atPair a i j ∧ M.atPair h (M.ordered i j) n

theorem dBCode (M : ZFCModel.{0}) (h a r : Nat) :
    M.D (fun t => BCode M (t h) (t a) (t r)) := by
  have p : M.D (fun t => ∀ n, M.mem n (t r) ↔
      ∃ i j z, z = M.ordered i j ∧ M.atPair (t a) i j ∧ M.atPair (t h) z n) := by
    int16410
  apply p.congr
  intro t
  constructor
  · intro u n
    refine (u _).trans ⟨?_,?_⟩
    · rintro ⟨i,j,_,rfl,v,w⟩
      exact ⟨i,j,v,w⟩
    · exact fun ⟨i,j,v,w⟩ => ⟨i,j,_,rfl,v,w⟩
  · intro u n
    refine (u _).trans ⟨?_,?_⟩
    · exact fun ⟨i,j,v,w⟩ => ⟨i,j,_,rfl,v,w⟩
    · rintro ⟨i,j,_,rfl,v,w⟩
      exact ⟨i,j,v,w⟩

theorem pairing_exists (M : ZFCModel.{0}) : ∃ h, Pairing M h := by
  obtain ⟨P,p⟩ := M.cartesian M.omega M.omega
  obtain ⟨h,m,u⟩ := M.omega_square p
  exact ⟨h,P,p,m,u⟩

theorem bcode_graph (m : M.Map a M.omega M.omega) :
    BCode M h a r ↔ ∀ n, M.mem n r ↔ ∃ z, M.mem z a ∧ M.atPair h z n := by
  have aux (n) : (∃ z, M.mem z a ∧ M.atPair h z n) ↔
      ∃ i j, M.atPair a i j ∧ M.atPair h (M.ordered i j) n := by
    constructor
    · rintro ⟨z,q,t⟩
      obtain ⟨i,_,rfl⟩ := m.1 _ q
      exact ⟨i,_,q,t⟩
    · exact fun ⟨i,j,q,t⟩ => ⟨M.ordered i j,q,t⟩
  exact ⟨fun b n => (b n).trans (aux n).symm,fun b n => (b n).trans (aux n)⟩

theorem bcode_exists (ph : Pairing M h) (m : M.Map a M.omega M.omega) :
    ∃ r, real M r ∧ BCode M h a r := by
  obtain ⟨_,_,mh,_⟩ := ph
  obtain ⟨r,t⟩ := M.cut M.omega (push a (M.env h))
    (fun v => ∃ z, M.mem z (v 1) ∧ M.atPair (v 2) z (v 0)) (by int16410)
  refine ⟨r,(M.laws.power_spec _ _).mpr (fun _ u => ((t _).mp u).1),
    (bcode_graph m).mpr (fun n => (t n).trans ?_)⟩
  exact ⟨And.right,fun ⟨z,hz,q⟩ => ⟨(pair_domain mh q).2,z,hz,q⟩⟩

variable (e : Inclusion M E)

theorem omega_square_image (p : M.Product M.omega M.omega P) :
    E.Product E.omega E.omega (e.j P) := by
  rw [← e.natural]
  intro z
  constructor
  · intro t
    obtain ⟨k,hk,rfl⟩ := (e.members _ _).mp t
    obtain ⟨i,j,hi,hj,rfl⟩ := (p _).mp hk
    exact ⟨_,_,(e.mem _ _).mpr hi,(e.mem _ _).mpr hj,e.ordered _ _⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp hx
    obtain ⟨j,hj,rfl⟩ := (e.members _ _).mp hy
    rw [← e.ordered,e.mem]
    exact (p _).mpr ⟨i,j,hi,hj,rfl⟩

theorem pairing_image (ph : Pairing M h) : Pairing E (e.j h) := by
  obtain ⟨P,p,m,u⟩ := ph
  refine ⟨e.j P,omega_square_image e p,?_,inj_image e m u⟩
  rw [← e.natural]
  exact map_image e m

theorem bcode_image (ph : Pairing M h) (m : M.Map a M.omega M.omega)
    (rcode : BCode M h a r) : BCode E (e.j h) (e.j a) (e.j r) := by
  obtain ⟨_,_,mh,_⟩ := ph
  have c := (bcode_graph m).mp rcode
  apply (bcode_graph (omega_map_image e m)).mpr
  intro z
  constructor
  · intro t
    obtain ⟨n,hn,rfl⟩ := (e.members _ _).mp t
    obtain ⟨i,hi,p⟩ := (c _).mp hn
    exact ⟨_,(e.mem _ _).mpr hi,(e.graph _ _ _).mpr p⟩
  · rintro ⟨k,hk,p⟩
    obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp hk
    obtain ⟨n,_,rfl⟩ := (e.members _ _).mp (pair_domain (map_image e mh) p).2
    exact (e.mem _ _).mpr ((c _).mpr ⟨i,hi,(e.graph _ _ _).mp p⟩)

/-- Recover a map in the source once its graph is the image of a source
relation. Totality and uniqueness reflect along the inclusion. -/
theorem omega_map_reflect (p : M.Product M.omega M.omega P) {g : M.obj}
    (sub : M.sub g P) (m : E.Map (e.j g) E.omega E.omega) :
    M.Map g M.omega M.omega := by
  have t : M.Rel M.omega M.omega g (M.atPair g) :=
    ⟨fun z hz => (p _).mp (sub _ hz),fun _ _ _ _ => Iff.rfl⟩
  rw [← e.natural] at m
  refine (t.map ?_).1
  intro i hi
  obtain ⟨hv,edge⟩ := m.2 _ ((e.mem _ _).mpr hi)
  obtain ⟨j,hj,q⟩ := (e.members _ _).mp hv
  rw [← q] at edge
  refine ⟨j,hj,(e.graph _ _ _).mp edge,?_⟩
  intro k _ w
  exact e.inj _ _ ((map_at m ((e.graph _ _ _).mpr w)).symm.trans q.symm)

/-- No new Baire function can have an old code in the same pairing.
The inverse-image cut is formed entirely in the source. -/
theorem bcode_old {a : E.obj} (ph : Pairing M h) (m : E.Map a E.omega E.omega)
    (b : BCode E (e.j h) a (e.j r)) :
    ∃ g, M.Map g M.omega M.omega ∧ e.j g = a := by
  obtain ⟨P,p,mh,ih⟩ := ph
  obtain ⟨g,t⟩ := M.cut P (push h (M.env r))
    (fun v => ∃ n, M.atPair (v 1) (v 0) n ∧ M.mem n (v 2)) (by int16410)
  change ∀ z, M.mem z g ↔ M.mem z P ∧ ∃ n, M.atPair h z n ∧ M.mem n r at t
  have sub : M.sub g P := fun _ u => ((t _).mp u).1
  have c := (bcode_graph m).mp b
  have p' := omega_square_image e p
  have incl : E.sub a (e.j P) := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := m.1 _ hz
    exact (p' _).mpr ⟨i,_,hi,(m.2 _ hi).1,rfl⟩
  have eq : e.j g = a := by
    apply E.laws.ext
    intro z
    constructor
    · intro hz
      obtain ⟨u,hu,rfl⟩ := (e.members _ _).mp hz
      obtain ⟨hp,n,edge,hn⟩ := (t _).mp hu
      obtain ⟨v,hv,edge'⟩ := (c _).mp ((e.mem _ _).mpr hn)
      have mh' := map_image e mh
      have ev := (map_at mh' ((e.graph _ _ _).mpr edge)).trans (map_at mh' edge').symm
      have q := inj_image e mh ih _ _ ((e.mem _ _).mpr hp) (incl _ hv) ev
      exact q.symm ▸ hv
    · intro hz
      obtain ⟨u,hu,rfl⟩ := (e.members _ _).mp (incl _ hz)
      have edge := (mh.2 _ hu).2
      have v := (c _).mpr ⟨_,hz,(e.graph _ _ _).mpr edge⟩
      exact (e.mem _ _).mpr ((t _).mpr ⟨hu,_,edge,(e.mem _ _).mp v⟩)
  exact ⟨g,omega_map_reflect e p sub (by rw [eq]; exact m),eq⟩

end IU13B.ModelBT.Wadge.Projective
