import IU822FairRat
import IU822FairMass
import IU822FairCompact
import IU822FairSets

namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code Budget MeasureLimits CodeChoice 
noncomputable section
universe u
variable {M : Type u} [L.Structure M]

def cap (U a b : M) : Prop :=
  ∀ C u v, mass C u v → sub C U → ¬ratioLT a b u v

def cheap (X a b : M) : Prop :=
  ∃ U, openCantor U ∧ sub X U ∧ cap U a b

def strict (X a b : M) : Prop :=
  ∃ c d, fraction c d ∧ ratioLT a b c d ∧ ¬cheap X c d

def approx (X a b U V : M) : Prop :=
  separates X U V ∧ ∃ T, meet2 U V T ∧ cap T a b

def regular (X : M) : Prop :=
  cantorSubset X ∧ ∀ a b, fraction a b → ¬zero a → ∃ U V, approx X a b U V

def coinValue (X v : M) : Prop :=
  ∀ p, mem p v ↔ ∃ a b, orderedPair p a b ∧ fraction a b ∧ strict X a b

def coinEntry (X p : M) : Prop :=
  ∃ v, orderedPair p X v ∧ coinValue X v

end
end IU822Internal.Fair


namespace IU822Internal.Code
universe u
variable {α : Type} {M : Type u} [L.Structure M]
open Oracle StrategyCoding DiagProb Fair Budget MeasureLimits CodeChoice 

theorem dcap (U a b : α) :
    Expressible (M := M) (fun valuation => cap (valuation U) (valuation a) (valuation b)) :=
  dall (dall (dall (dimp (dmass (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dimp (dsub (.inl (.inl (.inr ()))) (.inl (.inl (.inl U)))) (dnot (dratioLT (.inl (.inl (.inl a))) (.inl (.inl (.inl b))) (.inl (.inr ())) (.inr ())))))))

theorem dcheap (X a b : α) :
    Expressible (M := M) (fun valuation => cheap (valuation X) (valuation a) (valuation b)) :=
  dex (dand (dopenCantor (.inr ())) (dand (dsub (.inl X) (.inr ())) (dcap (.inr ()) (.inl a) (.inl b))))

theorem dstrict (X a b : α) :
    Expressible (M := M) (fun valuation => strict (valuation X) (valuation a) (valuation b)) :=
  dex (dex (dand (dfraction (.inl (.inr ())) (.inr ())) (dand (dratioLT (.inl (.inl a)) (.inl (.inl b)) (.inl (.inr ())) (.inr ())) (dnot (dcheap (.inl (.inl X)) (.inl (.inr ())) (.inr ()))))))

theorem dapprox (X a b U V : α) :
    Expressible (M := M) (fun valuation => approx (valuation X) (valuation a) (valuation b) (valuation U) (valuation V)) :=
  dand (dseparates X U V) (dex (dand (dmeet2 (.inl U) (.inl V) (.inr ())) (dcap (.inr ()) (.inl a) (.inl b))))

theorem dregular (X : α) :
    Expressible (M := M) (fun valuation => regular (valuation X)) :=
  dand (dcantorSubset X) (dall (dall (dimp (dfraction (.inl (.inr ())) (.inr ())) (dimp (dnot (dzero (.inl (.inr ())))) (dex (dex (dapprox (.inl (.inl (.inl (.inl X)))) (.inl (.inl (.inl (.inr ())))) (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ()))))))))

theorem dcoinValue (X v : α) :
    Expressible (M := M) (fun valuation => coinValue (valuation X) (valuation v)) :=
  dall (diff (dmem (.inr ()) (.inl v)) (dex (dex (dand (dorderedPair (.inl (.inl (.inr ()))) (.inl (.inr ())) (.inr ())) (dand (dfraction (.inl (.inr ())) (.inr ())) (dstrict (.inl (.inl (.inl X))) (.inl (.inr ())) (.inr ())))))))

theorem dcoinEntry (X p : α) :
    Expressible (M := M) (fun valuation => coinEntry (valuation X) (valuation p)) :=
  dex (dand (dorderedPair (.inl p) (.inl X) (.inr ())) (dcoinValue (.inl X) (.inr ())))

end IU822Internal.Code

namespace IU822Internal.Fair
open FirstOrder FirstOrder.Language Oracle StrategyCoding DiagProb Code Budget MeasureLimits CodeChoice 
noncomputable section
universe u
variable {M : Type u} [L.Structure M]


variable {h : M ⊨ zf}

def wt (X : M) (q : Q h) := mass X q.a.val q.b.val
def capQ (U : M) (q : Q h) := cap U q.a.val q.b.val
def coverQ (X : M) (q : Q h) := cheap X q.a.val q.b.val
def below (X : M) (q : Q h) := strict X q.a.val q.b.val
def appr (X : M) (q : Q h) (U V : M) := approx X q.a.val q.b.val U V

def ratOf (h : M ⊨ zf) {a b : M} (hf : fraction a b) : Q h :=
  ⟨⟨a,hf.1⟩,⟨b,hf.2.1⟩,Num.pos hf.2.2⟩

end
end IU822Internal.Fair
