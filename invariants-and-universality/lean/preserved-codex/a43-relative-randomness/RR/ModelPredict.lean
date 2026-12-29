import RR.ModelBudget
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

open Computes
open IU823FO.Machine (Smallest least)
variable {a b : Fn M}

theorem certPC (u : Computes (bit x) a) (v : Computes (bit x) b) :
    Check (bit x) (fun i => HaltCert x (a i) (b i)) :=
  (Finite.verifiedPC x v.left).both
    (Finite.rowPC v.left u.left (u.right.pair v.right) (kon 0))

def Fresh (x : Real M) (k s : N M) := Smallest (HaltCert x k) s

theorem freshPC (u : Computes (bit x) a) (v : Computes (bit x) b) :
    Check (bit x) (fun i => Fresh x (a i) (b i)) :=
  (certPC u v).both (checkEvery (T:=fun i j => ¬HaltCert x (a i) j)
    (certPC (u.ap ident.left) ident.right).neg v)

theorem fresh {x : Real M} {k : N M} (a : Halts x k) : ∃ s, Fresh x k s :=
  least (P:=HaltCert x k) ((certPC (x:=x) (kon k) ident).localPred (Num.norm (V.root M))) a

def predict (p : Fn M) (k s : N M) := tab (S (S k)) (fun i => p (cp s i))

def stream (x : Real M) (p : Fn M) (u : N M) :=
  if lo u ≤ lo (hi u) ∧ Fresh x (lo (hi u)) (hi (hi u))
  then cp 1 (predict p (lo (hi u)) (hi (hi u))) else 0

variable {p : Fn M}
theorem streamPC (h : Computes (bit x) p) : Computes (bit x) (stream x p) := by
  have d : Computes (bit x) (fun u => predict p (lo (hi u)) (hi (hi u))) :=
    Computes.tab (r:=fun u i => p (cp (hi (hi u)) i)) ident.right.left.succ.succ
      (h.ap (ident.left.right.right.pair ident.right))
  apply (((Check.le ident.left ident.right.left).both
    (freshPC ident.right.left ident.right.right)).choose ((kon 1).pair d) (kon 0)).cong
  intro t
  by_cases v : lo t ≤ lo (hi t) ∧ Fresh x (lo (hi t)) (hi (hi t)) <;> simp [stream,v]

theorem stream_mark (a : Enumerates (stream x p) W) (j w : N M) :
    Mark W j w ↔ ∃ k s, j ≤ k ∧ Fresh x k s ∧ w = predict p k s := by
  rw [a]
  simp only [stream,lo_cp,hi_cp]
  constructor
  · rintro ⟨t,v⟩
    split at v
    · rename_i l
      exact ⟨_,_,l.1,l.2,(cp_inj v).2.symm⟩
    exact (tagged_ne _ v).elim
  rintro ⟨k,s,l,g,rfl⟩
  exact ⟨cp k s,by simp only [lo_cp,hi_cp,ite_eq_left (And.intro l g)]⟩

theorem stream_sparse (a : Enumerates (stream x p) W) : Sparse W := by
  constructor
  · intro j w h
    obtain ⟨k,s,l,_,rfl⟩ := (stream_mark a j w).mp h
    rw [predict,lo_tab]
    exact ltS.mpr (monoS l)
  intro j w v h u e
  obtain ⟨k,s,_,l,rfl⟩ := (stream_mark a j w).mp h
  obtain ⟨k',s',_,l',rfl⟩ := (stream_mark a j v).mp u
  rw [predict,predict,lo_tab,lo_tab] at e
  obtain rfl := injS (injS e)
  obtain rfl := Smallest.eq l l'
  rfl

theorem prediction (h : Computes (bit x) p) (ml : MartinLof x r) :
    ∃ j, ∀ k s, j ≤ k → Fresh x k s →
      ¬ ∀ i, i < S (S k) → p (cp s i) = bit r i := by
  obtain ⟨U,u⟩ := represents (streamPC h).1
  obtain ⟨j,b⟩ := ml _ _ (streamPC h) u (stream_sparse u).budget
  refine ⟨j,fun k s l y q => b ⟨_,(stream_mark u j _).mpr ⟨k,s,l,y,rfl⟩,?_⟩⟩
  intro i d
  rw [predict,lo_tab] at d
  have v : Inside (fun i => p (cp s i)) := (h.ap ((kon s).pair ident)).1
  rw [predict,look_tab v d,q i d,bit_bool]

end RR.Internal
