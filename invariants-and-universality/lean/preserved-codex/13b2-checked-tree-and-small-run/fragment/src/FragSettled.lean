import FragDecode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open FirstTrace IU11121.Forcing
variable {l : List Formula} {p q r F E : V.obj}

open StemCode FixLabels
variable {π e d r B₀ R I N : V.obj} {W : Stock V}

structure Response (W : Stock V) (l : List Formula)
    (H A T f F g π e d r B₀ R I X K a : V.obj) : Prop where
  candidate : Candidate W H A T f (missing :: l)
  record : Record W f π e d r B₀ R I X K a
  walk : Walk V (V.app f (pres V).carrier) T a g
  master : FirstMaster V T (V.app f (C V)) (V.app f (pres V).carrier) a F g (V.sUnion F)
  reading : ∃ Y w, Reads V A T f F Y w
  transfer : Cross.Failure W a B₀ ↔ Slice.FailureIn V T V.omega (V.app f (C V))
    (V.app f W.Q) a B₀

theorem response (l : List Formula) (params : List V.obj) (c : Count V S)
    (b : Book V W.Q π e) (y : Decoder V W.Q π e d)
    (s : Stored W π e d r B₀ R) (w : Settled W N d r B₀ R I X K a) :
    ∃ k χ H A T f F g, Universe V k χ H ∧ V.sub S A ∧ (∀ x ∈ params, V.mem x A) ∧
      V.mem N A ∧ Response W l H A T f F g π e d r B₀ R I X K a := by
  let L := π :: e :: d :: r :: B₀ :: R :: I :: X :: K :: N :: params
  obtain ⟨k,χ,H,A,T,f,F,g,Y,z,h,u,j,m,p,t,b₀,v⟩ :=
    candidate_reading W (missing :: l) L c w.decision.1
  have b₁ : V.mem B₀ A := m _ (by simp [L])
  have q := u.record (List.mem_cons_self ..) b y s w
    (m _ (by simp [L])) (m _ (by simp [L])) (m _ (by simp [L])) (m _ (by simp [L]))
    b₁ (m _ (by simp [L])) (m _ (by simp [L])) (m _ (by simp [L])) (m _ (by simp [L])) p
  have eq := u.packets _ _ p b₁ w.decision.1 s.sub s.count
  rw [u.slice.d.omega,q.assignment,q.range] at eq
  exact ⟨_,_,_,_,_,_,_,_,h,j,fun x a => m x (by simp [L,a]),m _ (by simp [L]),
    u,q,t,b₀,⟨_,_,v⟩,eq⟩

end IU13B2.Dyadic.Fragment
