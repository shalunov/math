import CohenAssembly.Mass
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace CohenAssembly
open LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

variable {P : N M → N M → Real M → Prop} {e : N M}
open CohenInternal
open RR.Internal.Listing.Lottery.Shift
variable {a₀ b₀ u₀ p₀ : N M} {α β γ δ ε ζ η : Fn M}
variable {X Y Z : Γ → Real M} {I J K₀ H L Q T : Γ → N M} {p : N M}

def finer (v w : N M) := lo w ≤ lo v ∧ InCyl (sample v) w

theorem finerD (v : Num C I) (w : Num C J) : D C (fun z => finer (I z) (J z)) :=
  (w.lo.le v.lo).and (inCylD (sampleD v) w)

theorem finerPC (v : Computes o a) (w : Computes o b) :
    Check o (fun z => finer (a z) (b z)) :=
  (Check.le w.left v.left).both (inCylPC v w)

theorem finer.down (p : finer v w) (a : InCyl G v) : InCyl G w :=
  p.2.transfer (((sample_mem _).same a).mono p.1)

theorem finer.cyl (g : InCyl G w) (h : lo w ≤ i) : finer (Cyl G i) w :=
  ⟨by rw [Cyl,lo_tab];exact h,g.transfer ((sample_agrees _ _).mono h)⟩

def misses (T : Real M → Prop) (x : Real M) :=
  ∃ i, ∀ y, Agree x y i → ¬ T y

def regular (T : Real M → Prop) (x : Real M) :=
  T x ∨ misses T x

theorem misses_open (T : Real M → Prop) : Overt (misses T) := by
  rintro x ⟨i,h⟩
  exact ⟨i,fun y a => ⟨i,fun z b => h z (chain a b)⟩⟩

theorem missesD {F : N M → Real M → Prop} (u : ChoiceDef M F) (i : Num C I) (x : RV C X) :
    D C (fun z => misses (F (I z)) (X z)) := by
  apply D.exN;apply D.allR
  let y := RV.view (IU823FO.V.last C.up)
  exact (agreeD x.up.up y (Num.norm (IU823FO.V.last C)).up).imp (u i.up.up y).neg

theorem regular_code {F : N M → Real M → Prop} (d : ChoiceDef M F) (u : ∀ i, Overt (F i)) :
    ∃ D, Dense D ∧ ∀ x, AllOpen D x → ∀ i, regular (F i) x := by
  have a : ChoiceDef M (fun i => regular (F i)) :=
    fun i x => (d i x).or (missesD d i x)
  obtain ⟨D,v⟩ := open_code a (fun i => (u i).either (misses_open _))
  refine ⟨D,?_,fun x h i => (v _ _).mp (h i)⟩
  intro i w
  by_cases h : ∃ x, InCyl x w ∧ F i x
  · obtain ⟨x,p,r⟩ := h
    exact ⟨x,p,(v _ _).mpr (.inl r)⟩
  exact ⟨sample w,sample_mem _,(v _ _).mpr (.inr
    ⟨lo w,fun x b g => h ⟨x,(sample_mem _).transfer b,g⟩⟩)⟩

def row (e d a : N M) (B : Real M) (c l w m i : N M) (G : Real M) :=
  ∃ t, largeAt e d a B G l w m c i t

def hole (e d a : N M) (B : Real M) (c l w m : N M) (G : Real M) :=
  ∃ i, misses (row e d a B c l w m i) G

def thick (e d a : N M) (B : Real M) (c l w m u : N M) :=
  ∀ x, InCyl x u → ¬hole e d a B c l w m x

theorem rowD (e d a : N M) (B : Real M) (c : N M)
    (l : Num C L) (w : Num C Q) (m : Num C K₀) (i : Num C I) (x : RV C X) :
    D C (fun z => row e d a B c (L z) (Q z) (K₀ z) (I z) (X z)) := by
  apply D.exN
  exact largeAtD _ _ _ _ _ x.up l.up w.up m.up i.up (Num.norm (IU823FO.V.last _))

theorem row_open (e d a : N M) (B : Real M) (c l w m i : N M) :
    Overt (row e d a B c l w m i) := by
  rintro x ⟨t,r⟩
  exact ⟨t,fun y a => ⟨t,largeAt_change (same _ _) a r⟩⟩

theorem holeD (e d a : N M) (B : Real M) (c : N M)
    (l : Num C L) (w : Num C Q) (m : Num C K₀) (x : RV C X) :
    D C (fun z => hole e d a B c (L z) (Q z) (K₀ z) (X z)) := by
  apply D.exN;apply D.exN;apply D.allR
  let i := (Num.norm (IU823FO.V.last C)).up.up
  let j := (Num.norm (IU823FO.V.last C.up)).up
  let y := RV.view (IU823FO.V.last C.up.up)
  exact (agreeD x.up.up.up y j).imp (rowD _ _ _ _ _ l.up.up.up w.up.up.up m.up.up.up i y).neg

theorem hole_open (e d a : N M) (B : Real M) (c l w m : N M) :
    Overt (hole e d a B c l w m) := by
  rintro x ⟨i,v⟩
  obtain ⟨t,h⟩ := misses_open _ x v
  exact ⟨t,fun y g => ⟨i,h _ g⟩⟩

theorem thick_iff (e d a : N M) (B : Real M) (c l w m u : N M) :
    thick e d a B c l w m u ↔ ∀ v i, finer v u →
      ∃ x, InCyl x v ∧ row e d a B c l w m i x := by
  constructor
  · intro b v i f
    apply Classical.byContradiction
    intro g
    apply b (sample v) f.2
    exact ⟨i,lo v,fun x a y => g ⟨x,(sample_mem _).transfer a,y⟩⟩
  rintro g x b ⟨i,k,h⟩
  obtain ⟨z,y,r⟩ := g _ i (finer.cyl b (leP _ k))
  exact h _ ((agreeCyl y).mono (leQ _ _)) r

end CohenAssembly
