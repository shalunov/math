import MartinLR.Pieces
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Distribution
open Classical Computes RR.Internal.Chart RR.Internal.Consumer
open FirstJump.Internal.Shifted (Refines present)
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Majorants.Internal
universe u
variable {M : Model.{u}} {b B m r s t v x y E : Real M} {d e g i j n q w k l p : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z U : Γ → Real M} {I J K : Γ → N M}
variable {f a : Fn M}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5100
open FirstJump.Internal.Shifted (tests_for)
open RR.Internal.Cubical (chartD)

/-! The pair input is the proposed array and the inner sample. The
auxiliary coordinate is unrestricted. Each row fixes program and level
before all choices of output point or sample. -/

def BoxOK (h w : N M) :=
  ∀ b m s : Real M, ∀ a : M.obj, Brackets (val M a) →
    InCyl b (baseWord w) → Shows (tests w) (Chart.record (val M a)) →
    InCyl (join m s) (pairWord w) →
      Emits b (Chart.record (val M a)) m (lo (lo h)) (hi (lo h)) (hi h) s

theorem boxOKD (v : Num C I) (u : Num C J) :
    D C (fun z => BoxOK (I z) (J z)) := by
  apply allR; apply allR; apply allR; apply D.all
  let b := (RV.view (V.last C)).up.up.up
  let m := (RV.view (V.last C.up)).up.up
  let s := (RV.view (V.last C.up.up)).up
  let t := FnV.rd (V.last C.up.up.up)
  let Z := chartD t
  let w := u.up.up.up.up
  let h := v.up.up.up.up
  exact (bracketsD t).imp ((inCylD b w.lo).imp ((Consumer.showsD w.hi.lo Z).imp
    ((inCylD (m.join s) w.hi.hi.lo).imp (emitsD b Z m h.lo.lo h.lo.hi h.hi s))))

def Encodes (E : Real M) := ∀ h w, bit E (cp h w) = 1 ↔ BoxOK h w

theorem encode (M : Model.{u}) : ∃ E : Real M, Encodes E := by
  let v := Num.norm (V.root M)
  obtain ⟨E,p⟩ := mark_set BoxOK (boxOKD v.lo v.hi)
  exact ⟨E,fun h w => bit_one.trans (p h w)⟩

theorem Encodes.event (a : Encodes E) (p : Brackets f) :
    Event E b (Chart.record f) (cp d g) (join m s) t ↔ Emits b (Chart.record f) m (lo d) (hi d) g s := by
  constructor
  · rintro ⟨w,⟨r,v,q⟩,k,_⟩
    obtain ⟨A,rfl⟩ := p.inside.repr
    have z := (a _ _).mp r b m s A p v q k
    simpa only [lo_cp,hi_cp] using z
  intro u
  obtain ⟨l,h⟩ := u.window (coordinates p)
  obtain ⟨w,z,y⟩ := tests_for (Chart.record f) l
  let r := cp (Cyl b l) (cp w (cp (Cyl (join m s) (ev l)) (Cyl t 0)))
  have u₀ : baseWord r = Cyl b l := lo_cp _ _
  have u₁ : tests r = w := by simp only [tests,r,lo_cp,hi_cp]
  have u₂ : pairWord r = Cyl (join m s) (ev l) := by simp only [pairWord,r,lo_cp,hi_cp]
  have u₃ : seedWord r = Cyl t 0 := by simp only [seedWord,r,hi_cp]
  refine ⟨r,⟨(a _ _).mpr ?_,by rw [u₀]; exact own _ _,by rw [u₁]; exact z⟩,
    by rw [u₂]; exact own _ _,by rw [u₃]; exact own _ _⟩
  intro b' m' s' A c e i j
  rw [u₀] at e; rw [u₁] at i; rw [u₂] at j
  obtain ⟨v,q⟩ := agree_parts (agreeCyl j)
  simp only [lo_cp,hi_cp]
  exact h _ _ _ _ (coordinates c) (agreeCyl e) (y _ i) v q

theorem Encodes.trial (a : Encodes E) (p : Brackets f)
    (h : Trial E b (Chart.record f) (cp d g) n x) :
    Emits b (Chart.record f) (pairPart (pairPart x)) (lo d) (hi d) g (seedPart (pairPart x)) := by
  apply (a.event (t:=seedPart x) p).mp
  rw [split_join]
  obtain ⟨w,_,l,r⟩ := h
  exact ⟨w,l,r⟩

theorem Encodes.separate (a : Encodes E) (p : Brackets f)
    (l : Trial E b (Chart.record f) (cp d g) n x)
    (t : Trial E b (Chart.record f) (cp d i) k x) : g = i :=
  (a.trial p l).unique (a.trial p t)

def levelZero (_ : N M) : N M := 0

theorem zeroInside (M : Model.{u}) : Inside (levelZero (M:=M)) := graph_exists (Num.const 0)

theorem trimmed (E : Real M) : Trim E levelZero := by
  intro b g _ _ h m s n
  unfold levelZero
  rw [stretch_zero]
  exact size_le (P:=fun r => Trial E b (Chart.record g) h n (join (join m r) s))
    (fun {_ _ x} v => trialR E b _ h n (x:=fun z => join (join m (x z)) s)
      (((RV.const m).join v).join (RV.const s))) n

end MartinLR.Distribution
