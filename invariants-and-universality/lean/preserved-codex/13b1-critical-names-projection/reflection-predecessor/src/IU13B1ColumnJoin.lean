import IUBankReadout

/-! Assemble the two restrictions at a closure point of the §13.B.1 iteration.
Both objects are sets of the intermediate model. Only its own list entries
occur in Separation. The final membership relation and final section map
are used to verify the results, never as intermediate parameters. -/
namespace IU16410.ZFCModel.Columns13B1
open IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
universe u
variable {E F : ZFCModel.{u}}

def row (E : ZFCModel.{u}) (Z b i : E.obj) := E.app (E.app Z b) i

def entry (E : ZFCModel.{u}) (Z b i x : E.obj) :=
  ∃ r, E.atPair Z b r ∧ E.atPair r i x

variable {a J Z b i x : E.obj}

theorem entry_iff (h : output E a J E.omega Z) :
    entry E Z b i x ↔ E.mem b a ∧ E.mem i J ∧ row E Z b i = x := by
  obtain ⟨S,s,z⟩ := h
  constructor
  · rintro ⟨r,t,k⟩
    obtain ⟨ba,rs⟩ := pair_domain z t
    have g := (s _).mp rs
    refine ⟨ba,(pair_domain g k).1,?_⟩
    unfold row
    rw [map_at z t,map_at g k]
  · rintro ⟨ba,ij,rfl⟩
    exact ⟨_,(z.2 _ ba).2,(((s _).mp (z.2 _ ba).1).2 _ ij).2⟩

theorem row_real (h : output E a J E.omega Z) (hb : E.mem b a) (hi : E.mem i J) :
    E.mem (row E Z b i) (E.power E.omega) := by
  obtain ⟨S,s,z⟩ := h
  exact (((s _).mp (z.2 _ hb).1).2 _ hi).1

def covers (E : ZFCModel.{u}) (a J X Y : E.obj) :=
  ∀ x y, E.mem x (E.power E.omega) → E.mem y (E.power E.omega) →
    ∃ b i, E.mem b a ∧ E.mem i J ∧ row E X b i = x ∧ row E Y b i = y

/-- The indicator is tested at the distinguished bit d. Repetitions of the
same pair are permitted, including repetitions at different earlier stages. -/
theorem assemble_relation {X Y U d : E.obj} {A : F.obj} (j : Inclusion E F)
    (hX : output E a J E.omega X) (hY : output E a J E.omega Y)
    (hU : output E a J E.omega U) (cov : covers E a J X Y)
    (agree : ∀ b i, E.mem b a → E.mem i J →
      (E.mem d (row E U b i) ↔ F.atPair A (j.j (row E X b i)) (j.j (row E Y b i)))) :
    ∃ R, E.Rel (E.power E.omega) (E.power E.omega) R
      (fun x y => F.atPair A (j.j x) (j.j y)) := by
  obtain ⟨R,hR⟩ := E.relate (E.power E.omega) (E.power E.omega)
    (push X (push Y (push U (E.env d))))
    (fun s => ∃ b i t, entry E (s 2) b i (s 0) ∧ entry E (s 3) b i (s 1) ∧
      entry E (s 4) b i t ∧ E.mem (s 5) t)
    (by unfold entry; int16410)
  change E.Rel _ _ R (fun x y => ∃ b i t, entry E X b i x ∧ entry E Y b i y ∧
    entry E U b i t ∧ E.mem d t) at hR
  refine ⟨R,hR.1,?_⟩
  intro x y hx hy
  rw [hR.2 _ _ hx hy]
  constructor
  · rintro ⟨b,i,t,q,r,s,dt⟩
    obtain ⟨ba,ij,rfl⟩ := (entry_iff hX).mp q
    obtain ⟨_,_,rfl⟩ := (entry_iff hY).mp r
    obtain ⟨_,_,rfl⟩ := (entry_iff hU).mp s
    exact (agree b i ba ij).mp dt
  · intro p
    obtain ⟨b,i,ba,ij,rfl,rfl⟩ := cov x y hx hy
    exact ⟨b,i,_,(entry_iff hX).mpr ⟨ba,ij,rfl⟩,(entry_iff hY).mpr ⟨ba,ij,rfl⟩,
      (entry_iff hU).mpr ⟨ba,ij,rfl⟩,(agree b i ba ij).mpr p⟩

/-- The actual restriction of a fixed list of final section codes. No
selection of a code by the intermediate model is required. -/
theorem assemble_codes {X Y K : E.obj} {C : F.obj} (j : Inclusion E F)
    (hX : output E a J E.omega X) (hK : output E a J E.omega K)
    (cov : covers E a J X Y) (hC : F.Map C (F.power F.omega) (F.power F.omega))
    (agree : ∀ b i, E.mem b a → E.mem i J →
      F.atPair C (j.j (row E X b i)) (j.j (row E K b i))) :
    ∃ S, E.Map S (E.power E.omega) (E.power E.omega) ∧
      ∀ x, E.mem x (E.power E.omega) → j.j (E.app S x) = F.app C (j.j x) := by
  obtain ⟨S,hS⟩ := E.relate (E.power E.omega) (E.power E.omega) (push X (E.env K))
    (fun s => ∃ b i, entry E (s 2) b i (s 0) ∧ entry E (s 3) b i (s 1))
    (by unfold entry; int16410)
  change E.Rel _ _ S (fun x c => ∃ b i, entry E X b i x ∧ entry E K b i c) at hS
  have ok (x c) (p : ∃ b i, entry E X b i x ∧ entry E K b i c) :
      j.j c = F.app C (j.j x) := by
    obtain ⟨b,i,q,r⟩ := p
    obtain ⟨ba,ij,rfl⟩ := (entry_iff hX).mp q
    obtain ⟨_,_,rfl⟩ := (entry_iff hK).mp r
    exact (map_at hC (agree b i ba ij)).symm
  obtain ⟨m,t⟩ := hS.map (fun x hx => by
    obtain ⟨b,i,ba,ij,eq,_⟩ := cov x x hx hx
    refine ⟨_,row_real hK ba ij,
      ⟨b,i,(entry_iff hX).mpr ⟨ba,ij,eq⟩,(entry_iff hK).mpr ⟨ba,ij,rfl⟩⟩,?_⟩
    intro z _ hz
    apply j.inj
    exact (ok x z hz).trans ((congrArg (fun v => F.app C (j.j v)) eq.symm).trans
      (map_at hC (agree b i ba ij))))
  exact ⟨S,m,fun x hx => ok _ _ (t x hx)⟩

end IU16410.ZFCModel.Columns13B1
