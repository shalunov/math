import IU881Readout
/-! Uniform continuity on each of the label domains. Quantifiers
over lengths and pieces include nonstandard indices. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v I J a b F H : M.obj} {k n m l : N M}

open IU821FO
variable {G B : M.obj} {p x y : Real M}

def stableBit (M : Model.{u}) (G B : M.obj) (n i w : N M) :=
  ∃ j, ∀ x : Real M, InCyl x w → live M G B n x → bit (imageAt M B n x) i = j

theorem stableBitD (G B : M.obj) (n k : N M) (a : Num A i) :
    D A (fun t => stableBit M G B n k (i t)) := by
  apply D.exN; apply IU881.allR
  have z := RV.view (V.last A.up)
  exact (inCylD z a.up.up).imp ((liveD' _ _ (Num.const _) z).imp
    ((bitV (imageV _ (Num.const _) z) (Num.const _)).eq (Num.norm (V.last A)).up))

theorem outside_open (M : Model.{u}) (G B : M.obj) (n : N M) :
    Overt (fun x => ¬ live M G B n x) := by
  intro x h
  by_cases e : Env M G n x
  · obtain ⟨l,d⟩ := openO _ _ _ e
    exact ⟨l,fun y u t => t.1 (d _ u)⟩
  have t : OpenAt (IU821FO.entry M B n) (cp 0 0) x :=
    Classical.byContradiction fun no => h ⟨e,no⟩
  obtain ⟨l,d⟩ := openO _ _ _ t
  exact ⟨l,fun y u r => r.2 (d _ u)⟩

theorem bit_length (e : presents H p G B) (n i : N M) :
    ∃ l, ∀ x y, live M G B n x → live M G B n y → Agree x y l →
      bit (imageAt M B n x) i = bit (imageAt M B n y) i := by
  obtain ⟨U,u⟩ := mark_set (fun _ => stableBit M G B n i)
    (stableBitD _ _ _ _ (Num.norm (V.root _)).hi)
  have all (x) : OpenAt U 0 x := by
    by_cases v : live M G B n x
    · let j := bit (imageAt M B n x) i
      obtain ⟨k,d⟩ := openO _ _ _ (((e n x v).2.2 i j).mpr rfl)
      exact ⟨_,(u _ _).mpr ⟨j,fun y t h => ((e n y h).2.2 i j).mp (d _ (agreeCyl t))⟩,
        own x k⟩
    obtain ⟨k,d⟩ := outside_open _ _ _ _ x v
    exact ⟨_,(u _ _).mpr ⟨0,fun y t h => (d _ (agreeCyl t) h).elim⟩,own x k⟩
  obtain ⟨l,t⟩ := finite_cover all
  refine ⟨l,fun x y hx hy a => ?_⟩
  obtain ⟨w,d,r,c⟩ := t x
  obtain ⟨j,v⟩ := (u _ _).mp r
  exact (v _ c hx).trans (v _ (c.transfer (a.mono d)) hy).symm

def continuity (G B : M.obj) (n k l : N M) :=
  ∀ x y, live M G B n x → live M G B n y → Agree x y l →
    Agree (imageAt M B n x) (imageAt M B n y) k

theorem modD (G B : M.obj) {t : Γ → N M} (d : Num A i) (e : Num A j) (a : Num A t) :
    D A fun z => continuity G B (i z) (j z) (t z) := by
  apply IU881.allR; apply IU881.allR
  have x := (RV.view (V.last A)).up
  have y := RV.view (V.last A.up)
  exact (liveD' G B d.up.up x).imp ((liveD' G B d.up.up y).imp
    ((agreeD x y a.up.up).imp (agreeD (imageV B d.up.up x) (imageV B d.up.up y) e.up.up)))

theorem modulus (e : presents H p G B) (n k : N M) :
    ∃ l, continuity G B n k l := by
  apply D.ind (r:=fun k => ∃ l, continuity G B n k l) _ _ _ k
  · apply D.exN; exact modD _ _ (Num.const _) (Num.norm (V.root _)).up (Num.norm (V.last _))
  · exact ⟨0,fun _ _ _ _ _ i h => (lt0 i h).elim⟩
  rintro j ⟨m,d⟩
  obtain ⟨l,t⟩ := bit_length e n j
  refine ⟨plus m l,fun x y u v a i b => ?_⟩
  rcases ltS.mp b with rfl|g
  · exact t _ _ u v (a.mono (leQ _ _))
  exact d _ _ u v (a.mono (leP _ _)) _ g

end IU881.Freeze
