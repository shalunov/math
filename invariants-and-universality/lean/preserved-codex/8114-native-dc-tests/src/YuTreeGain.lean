import YuCylinder

/-! Finite conditional contraction over a stopping tree of arbitrary
internal depth. No assumption of external well-foundedness is used. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}

namespace Exit
variable {U a r : Real M} {k m n b : N M}

def Clear (U : Real M) (k m : N M) (a : Real M) :=
  ∀ i, i < m → ¬Ends U k i a

theorem clearD (U : Real M) (k : N M) (p : Num A i) (d : RV A x) :
    D A (fun z => Clear U k (i z) (x z)) := by
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt p.up).imp (endsD U (Num.const k) j d.up).neg

theorem clear_step (e : Clear U k m a) (v : ¬ Ends U k m a)
    (l : Agree a r m) : Clear U k (S m) r := by
  intro i h q
  have t := localization U k i r a (fun j u => (l j (tll u (ltS.mp h))).symm) q
  rcases ltS.mp h with rfl|p
  · exact v t
  exact e _ p t

theorem no_hits (e : Clear U k (S m) a) (l : Agree a r m) :
    ¬ Hits U k m r := by
  rintro ⟨i,h,p⟩
  exact e i (ltS.mpr h) (localization U k i r a (fun j u => (l j (tll u h)).symm) p)

theorem last_gain (b : N M) (e : Clear U k (S m) a) :
    Gain b (amount U k m a m) (amount U (S k) m a m) := by
  have t : amount U k m a m = 0 :=
    (Card.zero (P:=slice (PartAt U k m a m) m)
      (fun _ ⟨_,_,u,v⟩ => no_hits e u v)).value
  have s : amount U (S k) m a m = 0 := by
    apply Card.value; apply Card.zero
    rintro _ ⟨r,_,u,i,h,g⟩
    obtain ⟨j,p,l,_,rfl⟩ := previous g
    exact no_hits e u ⟨j,ll (leP _ _) h,l⟩
  rw [t,s,Gain,zero_stretch,p0]
  exact refl _

def Uniform (U : Real M) (b : N M) :=
  ∀ t, plus (stretch (charge U 0 t) b) (pow t) ≤ stretch (pow t) b

theorem uniform_of_gap {c : N M} (l : c < pow b) (h : Cap U b c) :
    Uniform U b := by
  intro t
  have u := stretch_mono t (Sle.mpr l)
  rw [show S c = plus c 1 by rw [show (1 : N M) = S 0 from rfl,ps,p0],
    stretch_add,scaled_pow] at u
  exact ll (monoL _ (h t)) u

theorem tree_gain (h : Uniform U b) (k t : N M) :
    ∀ m a, Clear U k m a →
      Gain b (amount U k (plus m t) a m) (amount U (S k) (plus m t) a m) := by
  apply D.ind (r:=fun d => ∀ m a, Clear U k m a →
      Gain b (amount U k (plus m d) a m) (amount U (S k) (plus m d) a m)) _ _ _ t
  · apply D.allN
    apply allR
    let d := (Num.norm (V.root M)).up.up
    let m := (Num.norm (V.last (base M))).up
    let a := RV.view (V.last (base M).up)
    exact (clearD U k m a).imp (gainD b (amountD U k (m.add d) a m)
      (amountD U (S k) (m.add d) a m))
  · intro m a v
    by_cases r : Ends U k m a
    · exact piece_gain r h _
    rw [p0]
    exact last_gain b (clear_step v r (r:=a) (fun _ _ => rfl))
  intro j ih m a v
  by_cases r : Ends U k m a
  · exact piece_gain r h _
  obtain ⟨p,g,y⟩ := bit_split a m 0 (.inl rfl)
  obtain ⟨q,u,z⟩ := bit_split a m 1 (.inr rfl)
  rw [ps,← sp]
  have l := leP (S m) j
  rw [parts_split l g u y z,parts_split l g u y z]
  exact gain_add (ih _ _ (clear_step v r g)) (ih _ _ (clear_step v r u))

def cost (U : Real M) (n k : N M) := size (Hits U k n) n
theorem costD (U : Real M) (n : N M) (p : Num A i) :
    Num A (fun z => cost U n (i z)) := by
  apply countD (P:=fun z => slice (Hits U (i z) n) n)
  apply D.exR
  let w := (Num.norm (V.last A)).up
  let a := RV.view (V.last A.up)
  exact (w.eq (cylD a (Num.const _))).and (hitsD U p.up.up (Num.const _) a)

theorem contraction (h : Uniform U b) (n k : N M) :
    Gain b (cost U n k) (cost U n (S k)) := by
  have q := tree_gain h k n 0 U (fun i t => (lt0 i t).elim)
  have e (j) : PartAt U j n U 0 = Hits U j n := by
    funext r
    exact propext ⟨And.right,fun t => ⟨fun _ l => (lt0 _ l).elim,t⟩⟩
  rw [zp,amount,amount,e,e] at q
  exact q

end Exit
end IU8114
