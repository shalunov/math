import IU13BStreamBits

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

variable {r s k l n u v w a b c h H K Z : M.obj}

theorem upper (a : M.mem i M.omega) (b : M.mem j M.omega) :
    ∃ k, M.mem k M.omega ∧ M.sub i k ∧ M.sub j k := by
  rcases M.omega_ord.2.2 _ _ a b with e|e|e
  · subst j
    exact ⟨i,a,fun _ t => t,fun _ t => t⟩
  · exact ⟨j,b,M.omega_ord.2.1 _ b _ e,fun _ t => t⟩
  exact ⟨i,a,fun _ t => t,M.omega_ord.2.1 _ a _ e⟩

def PrefixBound (M : ZFCModel.{0}) (o c r j n : M.obj) :=
  ∃ k, M.mem k o ∧ ∀ x y, MatchesWord M x y k →
    ∀ i, M.mem i n → (Bit M o c r j x i ↔ Bit M o c r j y i)

theorem prefix_bound (s : Stream M r) (a : M.mem j M.omega) :
    ∀ n, M.mem n M.omega → PrefixBound M M.omega (C M) r j n := by
  refine M.induct (push M.omega (push (C M) (push r (M.env j))))
    (fun q => PrefixBound M (q 1) (q 2) (q 3) (q 4) (q 0)) ?_ ?_ ?_
  · unfold PrefixBound MatchesWord
    repeat first | apply dBit | apply ZFCModel.D.atom | apply ZFCModel.D.iff |
      apply ZFCModel.D.every | apply ZFCModel.D.some | apply ZFCModel.D.both | apply ZFCModel.D.imp
  · exact ⟨_,M.laws.infinity.1.1,fun _ _ _ _ m => (M.laws.empty_spec _ m).elim⟩
  intro n hn e
  obtain ⟨k,hk,p⟩ := (show PrefixBound M M.omega (C M) r j n from e)
  obtain ⟨l,hl,q⟩ := modulus s a hn
  obtain ⟨v,hv,xk,xl⟩ := upper hk hl
  change PrefixBound M M.omega (C M) r j (M.succ n)
  refine ⟨v,hv,?_⟩
  intro x y w i hi
  rcases (M.mem_succ _ _).mp hi with t|rfl
  · exact p _ _ (fun _ h => w _ (xk _ h)) _ t
  exact q _ _ (fun _ h => w _ (xl _ h))

def Values (M : ZFCModel.{0}) (o c r j x y : M.obj) :=
  ∀ i, M.mem i y ↔ M.mem i o ∧ Bit M o c r j x i

theorem dValues (M : ZFCModel.{0}) (o c r j x y : ℕ) :
    M.D (fun v => Values M (v o) (v c) (v r) (v j) (v x) (v y)) := by
  unfold Values
  repeat first | apply dBit | apply ZFCModel.D.atom | apply ZFCModel.D.iff |
    apply ZFCModel.D.every | apply ZFCModel.D.both

def ExtensionMap (M : ZFCModel.{0}) (o c r j H : M.obj) :=
  M.Map H c c ∧ ∀ x y, M.atPair H x y → Values M o c r j x y

theorem build_map (M : ZFCModel.{0}) (r j : M.obj) :
    ∃ H, ExtensionMap M M.omega (C M) r j H := by
  obtain ⟨R,h⟩ := M.relate (C M) (C M) (push M.omega (push (C M) (push r (M.env j))))
    (fun v => Values M (v 2) (v 3) (v 4) (v 5) (v 0) (v 1)) (by apply dValues)
  change M.Rel (C M) (C M) R (Values M M.omega (C M) r j) at h
  obtain ⟨H,m,v⟩ := select h (fun x _ => by
    obtain ⟨y,t⟩ := M.cut M.omega (push M.omega (push (C M) (push r (push j (M.env x)))))
      (fun z => Bit M (z 1) (z 2) (z 3) (z 4) (z 5) (z 0)) (by apply dBit)
    exact ⟨y,(M.laws.power_spec _ _).mpr fun _ k => ((t _).mp k).1,t⟩)
  refine ⟨H,m,?_⟩
  intro x y e
  obtain ⟨u,hu,w⟩ := m.1 _ e
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) w
  exact v _ hu

end IU13B.ModelBT.Wadge.Rank.Successor
