import Absorb224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits out)
variable {i j t v s w p q h B C : M.obj}
variable {n k l : N M} {A₀ Δ Z : M.obj}
variable {x x' y' w' g : M.obj}

def Fills (M : Model.{u}) (I J H b A₀ K Δ Z v o : M.obj) :=
  ∃ x w y, M.mem x Z ∧ M.mem w v ∧ DegreesAt M J y ∧
    Joins M A₀ K Δ b x y ∧
    (∀ j, M.mem j (diff M J K) → read M y j = read M w j) ∧ IU224.orbit M J H y = o ∧
    DegreesAt M I x

def insertOrbit (M : Model.{u}) (I J H b A₀ K Δ Z v : M.obj) :=
  pick M.empty (Fills M I J H b A₀ K Δ Z v)

theorem insertD {x y : Γ → M.obj} (dx : V A x) (dy : V A y) :
    V A (fun t => insertOrbit M I J H b A₀ K Δ (x t) (y t)) := by
  apply V.pick (r:=fun t => Fills M I J H b A₀ K Δ (x t) (y t)) (V.const _)
  unfold Fills DegreesAt ArrayOf Joins BelowReal IU222FO.row
  repeat' first | with_reducible apply d_diff | with_reducible apply IU224.orbitV |
    with_reducible apply D.TLe | with_reducible apply D.allR | fc1
  all_goals place224

theorem exists_rep (act : Action M I G) (hZ : M.mem Z (orbits M I G)) :
    ∃ x, M.mem x Z ∧ DegreesAt M I x := by
  obtain ⟨x,dx,e⟩ := (IU224.orbits_mem _ _ _).mp hZ
  exact ⟨x,(IU224.rep_iff act hZ _).mpr ⟨dx,e.symm⟩,degMap.mpr dx⟩

theorem fill_mix (hx : M.mem x Z) (dx : DegreesAt M I x) (hw : M.mem w v)
    (dw : DegreesAt M (diff M J K) w)
    (q : Joins M A₀ K Δ b x (mix M J (diff M J K) b w r)) (H : M.obj) :
    Fills M I J H b A₀ K Δ Z v (IU224.orbit M J H (mix M J (diff M J K) b w r)) :=
  ⟨x,w,_,hx,hw,mixing_ok dw _ _ _,q,fun i hi => by
    rw [mixing_read (mask_sub _ _ _ hi),ite_eq_left hi],rfl,dx⟩

theorem insert_read (src : Action M I G) (act : Action M J H) (hb : IU222FO.Rows M J b)
    (p₀ : Preserves M J H b) (a₀ : Allocation M I G J H A₀ K Δ)
    (hZ : M.mem Z (orbits M I G))
    (hv : M.mem v (orbits M (diff M J K) (induced M J H (diff M J K))))
    (p : Fills M I J H b A₀ K Δ Z v o) : insertOrbit M I J H b A₀ K Δ Z v = o := by
  apply pick_spec p
  rintro _ ⟨x,w,y,hx,hw,dy,h,l,rfl,_⟩
  obtain ⟨x',w',y',hx',hw',dy',h',l',rfl,_⟩ := p
  exact absorbs src act hb p₀ a₀ (orbit_compare src hZ hx hx')
    (orbit_compare (induced_action act (mask_sub _ _)) hv hw hw') dy dy' h h' l l'

def inserting (M : Model.{u}) (I G J H b T A₀ K Δ g : M.obj) :=
  array M (IU224.Cross M T (orbits M I G)) fun z =>
    insertOrbit M I J H b A₀ K Δ (IU224.snd M z) (read M g (IU224.fst M z))

theorem insertArray (I G J H b T A₀ K Δ g : M.obj) :
    ArrayOf M (IU224.Cross M T (orbits M I G)) (fun z =>
      insertOrbit M I J H b A₀ K Δ (IU224.snd M z) (read M g (IU224.fst M z)))
    (inserting M I G J H b T A₀ K Δ g) := by
  apply array_spec
  apply insertD
  · unfold IU224.snd; apply V.pick; exact V.const _; fo
  apply V.rd (V.const _)
  unfold IU224.fst; apply V.pick; exact V.const _; fo

theorem inserted_at (ht : M.mem t T) (hZ : M.mem Z (orbits M I G)) (J H b A₀ K Δ g : M.obj) :
    read M (inserting M I G J H b T A₀ K Δ g) (M.ordered t Z) =
      insertOrbit M I J H b A₀ K Δ Z (read M g t) := by
  rw [array_read (insertArray _ _ _ _ _ _ _ _ _ _) ((IU224.cross_mem _ _ _ _).mpr ⟨ht,hZ⟩),
    (IU224.parts _ _).1,(IU224.parts _ _).2]

theorem insertion_maps (ad : AD M) (q : Numbered M I e) (src : Action M I G)
    (act : Action M J H) (hb : IU222FO.Rows M J b) (p₀ : Preserves M J H b)
    (a₀ : Allocation M I G J H A₀ K Δ)
    (hg : IU224.Maps M T (orbits M (diff M J K) (induced M J H (diff M J K))) g) :
    M.mem (inserting M I G J H b T A₀ K Δ g) (Witness M I G J H T) := by
  apply (IU224.maps_iff _ _ _).mpr
  have w := insertArray I G J H b T A₀ K Δ g
  refine ⟨fun z hz => ?_,fun z => (w z).trans
    (exists_congr fun i => and_congr_right fun hi => by rw [array_read w hi])⟩
  unfold IU224.Cross at hz
  obtain ⟨t,Z,ht,hZ,rfl⟩ := ((IU224.on_iff _ (p:=fun z => ∃ t Z, M.mem t T ∧
    M.mem Z (orbits M I G) ∧ z = M.ordered t Z) (by fo) _).mp hz).2
  obtain ⟨x,hx,dx⟩ := exists_rep src hZ
  obtain ⟨v,hv,dv⟩ := exists_rep (induced_action act (mask_sub _ _)) (hg.1 _ ht)
  obtain ⟨r,h⟩ := any_joins ad q a₀ dx v b
  rw [inserted_at ht hZ,insert_read src act hb p₀ a₀ hZ (hg.1 _ ht) (fill_mix hx dx hv dv h H)]
  exact (IU224.orbits_mem _ _ _).mpr ⟨_,degMap.mp (mixing_ok dv _ _ _),rfl⟩

end Joined224
