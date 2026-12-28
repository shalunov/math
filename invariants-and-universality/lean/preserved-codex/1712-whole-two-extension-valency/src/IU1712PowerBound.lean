import IU1712Budget
/-! An internal upper bound by enumerating legal graphs, using only the power of the vertex set. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2700000
noncomputable section
universe u
namespace IU1712.Join
open IUActualGroundForcing MixedBV.Ground MixedBV.Ground.Relative ZFSet
open IU1712.Code
variable {N L X Y Z D H K I E F T x y z a b : ZFSet.{u}} {m : Arrow}

variable (U : Space N) (B : FiniteFrame N)

include U in
theorem pushSubset (hy : Y ∈ N) (hd : D ∈ N) (he : E ∈ N) :
    ∃ C ∈ N, C ⊆ Y ∧ ∀ y ∈ Y, y ∈ C ↔ ∃ x ∈ D, pair x y ∈ E := by
  have hv := two hd he
  obtain ⟨C,hc,r⟩ := select U hy hv (Test.someIn U (parameter hv 0)
    (Test.edge U Slot.new input.up (parameter hv 1).up))
  exact ⟨C,hc,fun _ h => ((r _).mp h).1,fun _ h => (r _).trans (and_iff_right h)⟩

include U in
theorem monotonePower (hy : Y ∈ N) (p : Pow N X K) (q : Pow N Y T)
    (le : Below N X Y) : Below N K T := by
  obtain ⟨E,he,e⟩ := le
  have hv := two hy he
  obtain ⟨R,hr,sub,r⟩ := cutPairs U p.1 q.1 hv
    (d := fun D C => ∀ y ∈ Y, y ∈ C ↔ ∃ x ∈ D, pair x y ∈ E)
    (Test.every U (parameter hv 0).up.up ((Test.mem Slot.new Slot.new.up).iff
      (Test.someIn U Slot.new.up.up
        (Test.edge U Slot.new Slot.new.up (parameter hv 1).up.up.up.up))))
  have read (D C : ZFSet.{u}) (h : pair D C ∈ R) (x : ZFSet.{u}) :
      x ∈ D ↔ ∃ y ∈ C, pair x y ∈ E := by
    obtain ⟨hd,hc,a⟩ := (r _ _).mp h
    constructor
    · intro hx
      obtain ⟨y,hy,xy⟩ := maps e.1 (((p.2 _).mp hd).2 hx)
      exact ⟨y,(a y hy).mpr ⟨x,hx,xy⟩,xy⟩
    · rintro ⟨y,hy,xy⟩
      obtain ⟨z,hz,zy⟩ := (a y (((q.2 _).mp hc).2 hy)).mp hy
      exact e.2 _ _ _ zy xy ▸ hz
  refine ⟨R,hr,⟨sub,?_⟩,?_⟩
  · intro D hd
    obtain ⟨C,hc,s,k⟩ := pushSubset U hy (U.down p.1 hd) he
    refine ⟨C,(r _ _).mpr ⟨hd,(q.2 _).mpr ⟨hc,s⟩,k⟩,?_⟩
    intro A h
    obtain ⟨_,ha,t⟩ := (r _ _).mp h
    apply ZFSet.ext
    intro y
    by_cases h' : y ∈ Y
    · exact (t _ h').trans (k _ h').symm
    · exact iff_of_false (fun j => h' (((q.2 _).mp ha).2 j)) (fun j => h' (s j))
  · exact fun _ _ _ a b => ZFSet.ext fun x => (read _ _ a x).trans (read _ _ b x).symm

include U in
theorem selfMap (hl : L ∈ N) (m : Arrow) (D : ZFSet.{u}) :
    ∃ E ∈ N, MapTest m N omega L D L D E := by
  have hv : Params N (fun _ => L) := fun _ => hl
  obtain ⟨E,he,_,r⟩ := cutPairs U hl hl hv (d := Eq) (Test.eq Slot.new.up Slot.new)
  have put (x : ZFSet.{u}) (hx : x ∈ L) := (r x x).mpr ⟨hx,hx,rfl⟩
  have f : Code.Match N E := by
    intro i _ j _ k _ t _ ij kt
    rw [((r _ _).mp ij).2.2,((r _ _).mp kt).2.2]
  refine ⟨_,he,f,fun x hx => ⟨x,hx,put _ hx⟩,?_⟩
  intro x _ y _ xy
  obtain rfl := ((r _ _).mp xy).2.2
  refine ⟨?_,?_⟩
  · have b : Back N L D x L D x := ⟨_,he,f,fun z hz e => ⟨z,hz,e,put _ hz⟩⟩
    cases m with
    | ordinary => rfl
    | valency | forest => exact b
  intro i _ j _ ij
  obtain rfl := ((r _ _).mp ij).2.2
  refine ⟨Iff.rfl,?_⟩
  cases m with
  | ordinary | valency => rfl
  | forest => exact fun _ _ => Iff.rfl

include U B in
theorem allGraphs (m : Arrow) (hl : L ∈ N) (p : Pow N (prod L L) K) :
    Code.RosterCovers m N omega L K := by
  have hv : Params N (fun _ => L) := fun _ => hl
  obtain ⟨F,hf,s,r⟩ := cutPairs U p.1 p.1 hv (d := fun D H => D = H ∧ Guest N (kind m) L L H)
    ((Test.eq Slot.new.up Slot.new).and
      (Test.Guest U (kind m) (parameter hv 0).up.up (parameter hv 0).up.up Slot.new))
  refine ⟨F,hf,⟨?_,?_⟩,?_⟩
  · intro z hz
    obtain ⟨i,hi,H,hh,rfl⟩ := mem_prod.mp (s hz)
    have hN := U.down p.1 hh
    exact ⟨_,hi,_,hN,rfl,((legalIff U B m hl hl hN).mp ((r _ _).mp hz).2.2.2).1⟩
  · exact fun _ _ _ _ _ _ a b =>
      ((r _ _).mp a).2.2.1.symm.trans ((r _ _).mp b).2.2.1
  · intro D hd d
    have h := (p.2 D).mpr ⟨hd,fun _ k => mem_prod.mpr (d.1.1 _ k)⟩
    exact ⟨D,h,D,hd,(r _ _).mpr ⟨h,h,rfl,full U B hl hd d⟩,selfMap U hl m D⟩

include U B in
theorem schUpper (m : Arrow) (hl : L ∈ N) (ht : T ∈ N) (square : Below N (prod L L) L)
    (sch : PowerSize N L T) : Code.RosterCovers m N omega L T := by
  obtain ⟨Y,hy,y,E,he,e,_⟩ := sch
  obtain ⟨K,k⟩ := U.power (U.prod hl hl)
  have q : Pow N L Y := by
    refine ⟨hy,fun z => ⟨fun hz => ⟨U.down hy hz,fun t h => (y _ (U.down hy hz)).mp hz _ h⟩,
      fun hz => (y _ hz.1).mpr (fun _ h => hz.2 h)⟩⟩
  exact moveBudget U hl k.1 ht (chain U k.1 hy ht (monotonePower U hl k q square) ⟨_,he,e⟩)
    (allGraphs U B m hl k)

end IU1712.Join
end
