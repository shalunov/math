import S4104Orbits
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace IU4104.Successive
open IU4102 IU4103 IU4103.Form IU4101 IU4102.Native
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q θ K P j m z o : V}

variable {x y t : V}
theorem orbitRefl (hw : omega w) (x : V) : Ezero w x x := by
  obtain ⟨k,kw,_⟩ := hw.1.1
  exact ⟨k,kw,fun _ _ _ _ => Iff.rfl⟩

theorem orbitSymm (e : Ezero w x y) : Ezero w y x := by
  obtain ⟨k,kw,d⟩ := e
  exact ⟨k,kw,fun i h r b => (d i h r b).symm⟩

theorem orbitTrans (H : ZF V) (hw : omega w)
    (e : Ezero w x y) (f : Ezero w y t) : Ezero w x t := by
  obtain ⟨k,kw,d⟩ := e
  obtain ⟨l,lw,c⟩ := f
  have ow := omegaOrd H hw
  rcases comparable H ow kw lw with p|p
  · have u := subOfLe (ordMember ow lw) p
    exact ⟨l,lw,fun i h r b => (d i h (fun m => r (u i m)) b).trans (c i h r b)⟩
  exact ⟨k,kw,fun i h r b => (d i h r b).trans
    (c i h (fun m => r (ow.2 k kw l p _ m)) b)⟩

/-- The orbit carrier is a quotient by an actual internal projection,
whose kernel uses internally bounded disagreement, even for nonstandard w. -/
theorem orbitProjection (H : ZF V) (hw : omega w) :
    ∃ q, graph q (RealTape w) (Orbit w) ∧ onto q (Orbit w) ∧
      (∀ x y, RealTape w x → RealTape w y → (kernel q x y ↔ Ezero w x y)) ∧
      ∀ x A, val q x A → ∀ y, y ∈ A ↔ RealTape w y ∧ Ezero w x y := by
  obtain ⟨k,_,hk⟩ := hw.1.1
  obtain ⟨l,s⟩ := adjunction H k k
  obtain ⟨B,t⟩ := H.2.2.2.1 k l
  obtain ⟨X,d⟩ := graphSpace H w B
  have eq : el B = Bits := funext fun i => propext (binaryCarrier H hk s t i)
  have h (x) : x ∈ X ↔ RealTape w x :=
    (d x).trans (by change graph x (el w) (el B) ↔ _; rw [eq]; rfl)
  let T := fun x A : V => ∀ y, y ∈ A ↔ RealTape w y ∧ Ezero w x y
  obtain ⟨q,g,v⟩ := makeGraph (A:=RealTape w) (B:=Orbit w) H ⟨X,h⟩ T
    (ex (both (pairF 1 2 0) (.all (iffF (.mem 0 1)
      (both (binaryGraphF 4 0) (eZeroF 4 3 0)))))) (fun _ => w)
    (by intros; simp only [T,exS,andS,pairS,iffS,sat,binaryGraphS,eZeroS,push]; rfl)
    (fun x _ hx b => ⟨x,hx,b⟩) (by
      intro x _
      obtain ⟨A,c⟩ := sep H X (Ezero w x) (eZeroF 1 2 0) (push w fun _ => x)
        (by intro; simp only [eZeroS,push])
      have r : T x A := fun y => (c y).trans (and_congr_left fun _ => h y)
      exact ⟨A,fun D => ⟨fun u => ext H fun y => (u y).trans (r y).symm,fun e => e.symm ▸ r⟩⟩)
  refine ⟨q,g,?_,?_,fun x A e => ((v x A).mp e).2⟩
  · rintro A ⟨x,hx,c⟩
    exact ⟨x,(v x A).mpr ⟨hx,c⟩⟩
  intro x y hx hy
  constructor
  · rintro ⟨A,xa,ya⟩
    have e := ((v x A).mp xa).2
    have r := ((v y A).mp ya).2
    exact ((e y).mp ((r y).mpr ⟨hy,orbitRefl hw y⟩)).2
  intro xy
  obtain ⟨A,xa⟩ := total g hx
  have e := ((v x A).mp xa).2
  exact ⟨A,xa,(v y A).mpr ⟨hy,fun b => (e b).trans (and_congr_right fun _ =>
    ⟨orbitTrans H hw (orbitSymm xy),orbitTrans H hw xy⟩)⟩⟩
end IU4104.Successive
