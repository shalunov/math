import FirstJump.Internal.Shifted.Tail
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open RR.Internal.Chart RR.Internal.Consumer Computes
variable {B b X Y r s t a c m : Real M} {n v k₀ : N M}


open Listing Cubical Listing.Lottery.Shift
open FirstJump.Majorants.Internal (baseWord tests pairWord seedWord Event Live Hit OpenTrim bracketsD)
open Listing.Lottery.Shift.Energy (agree_parts)
variable {E u : Real M} {h : N M} {f : Fn M}

def FitsBox (h w : N M) :=
  ∀ b m u s : Real M, ∀ a : M.obj, Brackets (val M a) →
    InCyl b (baseWord w) → Shows (tests w) (Chart.record (val M a)) → Hit w (join m u) s →
      successful b (Chart.record (val M a)) m u h s

theorem fitsBoxD (p : Num A i) (q : Num A j) :
    D A (fun z => FitsBox (i z) (j z)) := by
  apply allR
  apply allR
  apply allR
  apply allR
  apply D.all
  let b := (RV.view (V.last A)).up.up.up.up
  let m := (RV.view (V.last A.up)).up.up.up
  let u := (RV.view (V.last A.up.up)).up.up
  let s := (RV.view (V.last A.up.up.up)).up
  let f := FnV.rd (V.last A.up.up.up.up)
  let Z := chartD f
  let w := q.up.up.up.up.up
  let a := p.up.up.up.up.up
  exact (bracketsD f).imp ((inCylD b w.lo).imp ((Consumer.showsD w.hi.lo Z).imp
    (((inCylD (m.join u) w.hi.hi.lo).and (inCylD s w.hi.hi.hi)).imp
      (rawD b Z m u a.lo.lo a.hi.pred (conditionedD a.lo.hi s)))))

def Codes (E : Real M) := ∀ h w, bit E (cp h w) = 1 ↔ FitsBox h w

theorem codes_exist (M : Model.{u}) : ∃ E : Real M, Codes E := by
  let v := Num.norm (V.root M)
  obtain ⟨E,t⟩ := mark_set FitsBox (fitsBoxD v.lo v.hi)
  exact ⟨E,fun h w => bit_one.trans (t h w)⟩

theorem Codes.event (e : Codes E) (p : Brackets f) :
    Event E b (Chart.record f) h (join m u) s ↔ successful b (Chart.record f) m u h s := by
  constructor
  · rintro ⟨w,⟨t,v,z⟩,k⟩
    obtain ⟨a,rfl⟩ := p.inside.repr
    exact (e h w).mp t b m u s a p v z k
  intro g
  obtain ⟨l,a⟩ := raw_open (coordinates p) g
  obtain ⟨w,t,v⟩ := tests_for (Chart.record f) l
  let r := cp (Cyl b l) (cp w (cp (Cyl (join m u) (ev l)) (Cyl s l)))
  have z : baseWord r = Cyl b l := lo_cp _ _
  have i : tests r = w := by simp only [tests,r,lo_cp,hi_cp]
  have j : pairWord r = Cyl (join m u) (ev l) := by simp only [pairWord,r,lo_cp,hi_cp]
  have k : seedWord r = Cyl s l := by simp only [seedWord,r,hi_cp]
  refine ⟨r,⟨(e _ _).mpr ?_,by rw [z];exact own _ _,by rw [i];exact t⟩,
    by unfold FirstJump.Majorants.Internal.Hit;rw [j,k];exact ⟨own _ _,own _ _⟩⟩
  intro b' m' u' s' G y b₁ z₁ e₁
  rw [z] at b₁
  rw [i] at z₁
  unfold FirstJump.Majorants.Internal.Hit at e₁
  rw [j,k] at e₁
  obtain ⟨m₁,u₁⟩ := agree_parts (agreeCyl e₁.1)
  exact a _ _ _ _ _ (coordinates y) (agreeCyl b₁) (v _ z₁) m₁ u₁
    (conditioned_agree _ (agreeCyl e₁.2))

theorem Codes.trim (e : Codes E) : OpenTrim E lev := by
  intro b g v _ h m s
  apply Thin.sub (cheaper (raw_price b (Chart.record g) (conditioned (hi (lo h)) s) m
    (lo (lo h)) (pred (hi h))) (b:=lev h) ?_)
  · exact fun _ d => (e.event v).mp d
  unfold lev
  rcases casesN (hi h) with a|⟨n,a⟩
  · rw [a];exact zle _
  rw [a,pred_s]
  exact .inl rfl

theorem Codes.matches (e : Codes E) (p : Brackets f) {d : N M}
    (q : Row b (Chart.record f) m r (lo d) (conditioned (hi d) s)) :
    Event E b (Chart.record f) (chartRow d (S n)) (join m u) s ↔
      level (join (present b (Chart.record f) (conditioned (hi d) s)) m) (hi (lo d)) n u :=
  (e.event p).trans ((successful_row _ _ _ _ _ _ _).trans
    (raw_exact (coordinates p) q.1 (q.2 n).2.2))

end FirstJump.Internal.Shifted
