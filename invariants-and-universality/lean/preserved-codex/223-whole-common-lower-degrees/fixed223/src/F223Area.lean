import F223Blocks
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding
variable {X Y' E' : N M → Prop} {i' j' a₀ b₀ l t₀ s : N M} {f g p q : Fn M}
variable {i₀ j₀ w₀ : N M} {P R : Real M → Prop}
variable {Z Z' : N M → Prop} {A₁ B₁ C₁ : N M → N M → Prop}

def below (m i : N M) := i < m
def area (m n : N M) := count (grid (below m) (below n))

theorem below_fin (m : N M) : finite (below m) :=
  ⟨fun i => i.lt (Num.const _),(range_card _).bounded⟩

theorem area_card (m n : N M) : IU821FO.Card (grid (below m) (below n)) (area m n) :=
  finite_card (grid_fin (below_fin _) (below_fin _))

theorem grid_card (a : IU821FO.Card X m) (b : IU821FO.Card Y' n) :
    IU821FO.Card (grid X Y') (area m n) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  let f := fun i => cp (val M u (lo i)) (val M v (hi i))
  have t : Inside f := by
    let i := Num.norm (V.root M)
    exact graph_exists (((FnV.fixed (fnVal M u)).call i.lo).cp
      ((FnV.fixed (fnVal M v)).call i.hi))
  apply (area_card m n).map t
  · intro i j c d e
    have p := hu.1 _ _ c.1 d.1 (cp_inj e).1
    have q := hv.1 _ _ c.2 d.2 (cp_inj e).2
    exact (unpair _).symm.trans ((congr (congrArg cp p) q).trans (unpair _))
  intro i
  constructor
  · intro z
    obtain ⟨j,p,r⟩ := (hu.2 _).mp z.1
    obtain ⟨k,q,s⟩ := (hv.2 _).mp z.2
    refine ⟨cp j k,by simp only [grid,blocks,below,lo_cp,hi_cp]; exact ⟨p,q⟩,?_⟩
    simp only [f,lo_cp,hi_cp,r,s,unpair]
  rintro ⟨j,h,rfl⟩
  simp only [grid,blocks,f,lo_cp,hi_cp]
  exact ⟨hu.has h.1,hv.has h.2⟩

theorem area_swap (m n : N M) : area m n = area n m :=
  (flip_pair (X:=below m) (A₁:=fun _ => below n) (Y':=below n) (B₁:=fun _ => below m)
    (area_card m n) (fun _ _ => and_comm)).eq (area_card _ _)

theorem area_pow (m n : N M) : area m (pow n) = stretch m n := by
  have e : grid (below m) (Level n) = Copies (below m) n := by
    funext i
    exact propext ⟨fun v => ⟨_,_,(unpair _).symm,v⟩,fun v => (unpack v).2⟩
  exact (grid_card (X:=below m) (range_card m) (level_count n)).eq
    (e.symm ▸ stretch_range m n)

theorem area_distrib (a b c : N M) :
    area a (plus b c) = plus (area a b) (area a c) := by
  have p : IU821FO.Card (points (below b) (below c)) (plus b c) :=
    points_card (range_card _) (range_card _)
  exact (grid_card (X:=below a) (range_card a) p).eq (blocks_add (X:=below a)
    (A₁:=fun _ => below b) (B₁:=fun _ => below c) (area_card a b) (area_card a c))

theorem area_distrib' (a b c : N M) :
    area (plus a b) c = plus (area a c) (area b c) := by
  rw [area_swap,area_distrib,area_swap c a,area_swap c b]

theorem area_mono (n : N M) (e : m ≤ l) : area m n ≤ area l n :=
  (area_card m n).subset (area_card l n) (fun _ a => ⟨tll a.1 e,a.2⟩)

theorem area_stretch (m n k : N M) :
    area (stretch m k) n = stretch (area m n) k := by
  apply D.ind (r:=fun i => area (stretch m i) n = stretch (area m n) i) _ _ _ k
  · let i := Num.norm (V.root M)
    let j := Num.norm (V.last (base M))
    exact (countD (P:=fun t => grid (below (stretch m (asN M t))) (below n))
      ((j.lo.lt (stretchD (Num.const _) i.up)).and (j.hi.lt (Num.const _)))).eq
      (stretchD (Num.const _) i)
  · simp only [stretch_zero]
  intro j h
  rw [stretch_s,area_distrib',h,stretch_s]

end IU223FO.Fixed
