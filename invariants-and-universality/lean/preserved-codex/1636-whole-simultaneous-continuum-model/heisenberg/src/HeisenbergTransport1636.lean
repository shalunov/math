import HeisenbergLanguage1636
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
namespace IU1636.Relative
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound collect collect_df collect_iff)
open IU1634 IU1634.Native IU1634.Native.Lock IU1634.Native.Canvas
open IU1634.Native.Canvas.System
open IU1634.Native.Face (totalize)
variable {V : ZFCModel.{0}} {P Q : Poset V} {G : Set V.obj}
  {X Y Z A B C D S T R k K o p q r a b f i j x y t : V.obj}
namespace Interval
open IU1634.Native.Palette (pair_of)
open Face (Within)
variable {U W F L M H I J E w z n m d e : V.obj}
namespace Heisenberg
open IU16410 (Sets GroupCode Point DG)
open scoped Classical
open BorelHosts (Reads Family Event)
open Discrete (Bits Standard constant)
variable {𝒳 : Type} {𝒞 : V.Ctx 𝒳}
variable {α β γ : V.obj → V.obj} {δ : V.obj → V.obj → V.obj}
variable {ρ σ : V.obj → Prop} {ψ : V.obj → V.obj → Prop}
open Charts Sparse Fold Exponents
variable {G H D' : GroupCode V}
variable {P' : Presentation V X} {Q' : Presentation V Y} {R' : Presentation V U}
open Cyclic
variable {C : Circle V} {n' j' : V.N}
variable {x' y' : Point G} {z' : Point H}  {i' k' : V.N}
variable {P₁ : Presentation V G.carrier} {P₂ : Presentation V H.carrier}
  {P₃ : Presentation V D'.carrier} {N g h u v : V.obj}
open scoped commutatorElement
open Cosets
variable {T' W' : GroupCode V} {D : GroupCode V}
variable {b' : Bilinear G G D} {u' v' w' : Point D}
variable {A' : Twist b'} {K' : Point G → Prop} {c' : Character K' D}
variable {L' : Cube D G.carrier} {m' : Bilinear G G D}

theorem commutes (p : Arrow G H) (x y) : p.val ⁅x,y⁆ = ⁅p.val x,p.val y⁆ := by
  simp only [commutatorElement_def,p.times,p.inverse]

theorem onto_two (p : Arrow G H) (e : Function.Surjective p.val) (a : Two G) : Two H := by
  intro x y z
  obtain ⟨x,rfl⟩ := e x
  obtain ⟨y,rfl⟩ := e y
  obtain ⟨z,rfl⟩ := e z
  rw [←commutes,←commutes,a,p.one]

theorem onto_law (p : Arrow G H) (e : Function.Surjective p.val) (a : LawAt t n' G) :
    LawAt t n' H := by
  constructor
  · intro i x
    obtain ⟨x,rfl⟩ := e x
    rw [←p.pow,a.1 i,p.one]
  intro i x y
  obtain ⟨x,rfl⟩ := e x
  obtain ⟨y,rfl⟩ := e y
  rw [←commutes,←p.pow,a.2 i,p.one]

theorem represent (r : Realization P₁) :
    ∃ q : Arrow G (Conjugation.group r.group), Function.Surjective q.val := by
  let h (x : Point G) : Point (Conjugation.group r.group) :=
    ⟨P₁.put x.v,(r.domain _).mpr ⟨_,x.mem,rfl⟩⟩
  refine ⟨⟨h,fun x => P₁.encode x.val,fun x y => Point.ext (r.times x y).symm⟩,?_⟩
  intro x
  obtain ⟨y,e⟩ := r.along x.mem
  exact ⟨y,Point.ext e⟩

theorem presented (r : Realization P₁) (a : Two G) (h : LawAt t n' G) :
    Model V.toSets r.R r.M (P₁.put G.id) r.J P₁.K ∧
    Bound V.toSets t n'.val r.R r.M (P₁.put G.id) r.J := by
  obtain ⟨p,e⟩ := represent r
  let H := Conjugation.group r.group
  exact ⟨⟨r.group,(class_iff H).mpr (onto_two p e a),r.std,r.inv,r.table.2⟩,
    (bound_iff H _ _).mpr (onto_law p e h)⟩

theorem cases (s : Stage V) (t : V.obj) (p : 0 < n') : Universal (LawAt t n') := by
  by_cases h : t = V.empty
  · obtain ⟨H,Q,l,a,b,w⟩ := s.exponent p
    exact ⟨H,Q,l,a,⟨fun _ => b,fun u => (u h).elim⟩,fun _ g z e => w _ g z (e.1 h)⟩
  obtain ⟨H,Q,l,a,b,w⟩ := s.derived p
  exact ⟨H,Q,l,a,⟨fun u => (h u).elim,fun _ => b⟩,fun _ g z e => w _ g z (e.2 h)⟩

theorem hosts (c : V.Equinum (V.power V.omega) V.omegaTwo) (d : Displays V) :
    Hosts V.toSets := by
  obtain ⟨s⟩ := stage c d
  intro tag n hn j
  let k : V.N := ⟨_,hn⟩
  have u : 0 < k := N.pos (fun e => j (congrArg N.val e))
  obtain ⟨G,P,l,a,b,w⟩ := cases s tag u
  obtain ⟨r⟩ := realize l
  obtain ⟨e,t⟩ := presented r a b
  refine ⟨_,_,_,_,_,e,t,?_⟩
  intro X M o I h i y z
  let H := Conjugation.group h
  obtain ⟨p,m⟩ := w H ((class_iff H).mp i) (IU16410.ZFCModel.trans z (IU16410.small_of_equinum c))
    ((bound_iff H tag k).mp y)
  obtain ⟨f,v,_⟩ := Summands.into r p m
  exact ⟨f,v⟩

end Heisenberg
end Interval
end IU1636.Relative
