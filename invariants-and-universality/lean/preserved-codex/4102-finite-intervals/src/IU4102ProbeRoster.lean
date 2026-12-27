import IU4102ClassProbes
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def PackedTest (w L P B N i I S z u v t D k j : V) : Prop :=
  ∃ n m, n ∈ w ∧ m ∈ w ∧ CoordinateRead I S z u v t j i z n m ∧ Probe L P B N i D k n m

def packedTestF (w L P B N i I S z u v t D k j : Nat) : F :=
  ex <| ex <| both (.mem 1 (w+2)) <| both (.mem 0 (w+2)) <| both
    (coordinateReadF (I+2) (S+2) (z+2) (u+2) (v+2) (t+2) (j+2) (i+2) (z+2) 1 0)
    (probeF (L+2) (P+2) (B+2) (N+2) (i+2) (D+2) (k+2) 1 0)

theorem packedTestS (s : Nat → V) (w L P B N i I S z u v t D k j : Nat) :
    sat (packedTestF w L P B N i I S z u v t D k j) s ↔ PackedTest
      (s w) (s L) (s P) (s B) (s N) (s i) (s I) (s S) (s z) (s u) (s v) (s t) (s D) (s k) (s j) := by
  simp only [packedTestF,PackedTest,exS,andS,sat,coordinateReadS,probeS,push]

def ProbeReal (w L P B N i I S z u v t D k x : V) : Prop :=
  fam x (el w) ∧ ∀ j b, val x j b ↔ j ∈ w ∧
    ((PackedTest w L P B N i I S z u v t D k j ∧ succ z b) ∨
      (¬ PackedTest w L P B N i I S z u v t D k j ∧ b = z))

def probeBitF (w L P B N i I S z u v t D k j b : Nat) : F :=
  let p := packedTestF w L P B N i I S z u v t D k j
  alt (both p (succF z b)) (both (.imp p .bot) (.eq b z))

def probeRealF (w L P B N i I S z u v t D k x : Nat) : F :=
  both (rankFamF w x) <| .all <| .all <| iffF (valF (x+2) 1 0) <| both (.mem 1 (w+2))
    (probeBitF (w+2) (L+2) (P+2) (B+2) (N+2) (i+2) (I+2) (S+2) (z+2) (u+2)
      (v+2) (t+2) (D+2) (k+2) 1 0)

theorem probeRealS (s : Nat → V) (w L P B N i I S z u v t D k x : Nat) :
    sat (probeRealF w L P B N i I S z u v t D k x) s ↔ ProbeReal
      (s w) (s L) (s P) (s B) (s N) (s i) (s I) (s S) (s z) (s u) (s v) (s t) (s D) (s k) (s x) := by
  simp only [probeRealF,ProbeReal,probeBitF,andS,rankFamS,sat,iffS,valS,orS,succS,packedTestS,push,Not]

theorem probeRealExists (H : ZF V) (w L P B N i I S z u v t D k : V) :
    ∃ x, ∀ y, ProbeReal w L P B N i I S z u v t D k y ↔ y = x := by
  obtain ⟨x,gx,ex'⟩ := makeGraph (A := el w) (B := fun _ => True) H ⟨w,fun _ => Iff.rfl⟩
    (fun j b => (PackedTest w L P B N i I S z u v t D k j ∧ succ z b) ∨
      (¬ PackedTest w L P B N i I S z u v t D k j ∧ b = z))
    (ex (both (pairF 1 2 0) (probeBitF 3 4 5 6 7 8 9 10 11 12 13 14 15 16 2 0)))
    (push w (push L (push P (push B (push N (push i (push I (push S (push z (push u
      (push v (push t (push D fun _ => k)))))))))))))
    (by intros; simp only [exS,andS,pairS,probeBitF,orS,succS,packedTestS,sat,push,Not])
    (fun _ _ _ _ => trivial) (by
      intro j _
      by_cases q : PackedTest w L P B N i I S z u v t D k j
      · obtain ⟨o,so⟩ := adjunction H z z
        have so' : succ z o := so
        refine ⟨o,fun b => ⟨?_,fun e => .inl ⟨q,e.symm ▸ so'⟩⟩⟩
        rintro (⟨_,s⟩|⟨no,_⟩)
        · exact succEq H s so'
        · exact (no q).elim
      · exact ⟨z,by intro b; simp [q]⟩)
  exact ⟨x,fun y => ⟨fun h => graphValUnique H h.1 gx fun j b =>
    (h.2 j b).trans (ex' j b).symm,fun e => e.symm ▸
      (show ProbeReal w L P B N i I S z u v t D k x from ⟨gx,ex'⟩)⟩⟩

theorem probeRealExact (H : ZF V) {w a L P B N i I S z u v t D D' k l x y : V}
    (plan : CoordinatePlan w a I S z u v t) (ia : i ∈ a)
    (rx : ProbeReal w L P B N i I S z u v t D k x)
    (ry : ProbeReal w L P B N i I S z u v t D' l y) :
    x = y ↔ ProbeEq w L P B N i D k D' l := by
  obtain ⟨o,so⟩ := adjunction H z z
  have so' : succ z o := so
  have zo := succMem so'
  have ne : o ≠ z := fun e => plan.root.2 z (e ▸ zo)
  have read {D k x : V} (r : ProbeReal w L P B N i I S z u v t D k x)
      {j n m : V} (jw : j ∈ w) (nw : n ∈ w) (mw : m ∈ w)
      (co : CoordinateRead I S z u v t j i z n m) : val x j o ↔ Probe L P B N i D k n m := by
    refine (r.2 j o).trans ⟨?_,fun h => ⟨jw,.inl ⟨⟨n,m,nw,mw,co,h⟩,so'⟩⟩⟩
    rintro ⟨_,⟨⟨r,s,_,_,co',p⟩,_⟩|⟨_,e⟩⟩
    · obtain ⟨_,_,e,e'⟩ := plan.unique j i z r s i z n m co' co
      subst r; subst s
      exact p
    · exact (ne e).elim
  constructor
  · rintro rfl n m nw mw
    obtain ⟨j,jw,co⟩ := plan.onto i z n m ia plan.root.1 nw mw
    exact (read rx jw nw mw co).symm.trans (read ry jw nw mw co)
  · intro h
    have eq (j : V) : PackedTest w L P B N i I S z u v t D k j ↔
        PackedTest w L P B N i I S z u v t D' l j :=
      ⟨fun ⟨n,m,nw,mw,co,p⟩ => ⟨n,m,nw,mw,co,(h n m nw mw).mp p⟩,
        fun ⟨n,m,nw,mw,co,p⟩ => ⟨n,m,nw,mw,co,(h n m nw mw).mpr p⟩⟩
    exact graphValUnique H rx.1 ry.1 fun j b => by rw [rx.2,ry.2,eq]

def ProbeRoster (w L P B N i I S z u v t D f : V) : Prop :=
  fam f (el w) ∧ ∀ k x, val f k x ↔ k ∈ w ∧ ProbeReal w L P B N i I S z u v t D k x

def probeRosterF (w L P B N i I S z u v t D f : Nat) : F :=
  both (rankFamF w f) <| .all <| .all <| iffF (valF (f+2) 1 0) <| both (.mem 1 (w+2))
    (probeRealF (w+2) (L+2) (P+2) (B+2) (N+2) (i+2) (I+2) (S+2) (z+2) (u+2)
      (v+2) (t+2) (D+2) 1 0)

theorem probeRosterS (s : Nat → V) (w L P B N i I S z u v t D f : Nat) :
    sat (probeRosterF w L P B N i I S z u v t D f) s ↔ ProbeRoster
      (s w) (s L) (s P) (s B) (s N) (s i) (s I) (s S) (s z) (s u) (s v) (s t) (s D) (s f) := by
  simp only [probeRosterF,ProbeRoster,andS,rankFamS,sat,iffS,valS,probeRealS,push]

theorem probeRosterExists (H : ZF V) (w L P B N i I S z u v t D : V) :
    ∃ f, ∀ g, ProbeRoster w L P B N i I S z u v t D g ↔ g = f := by
  obtain ⟨f,gf,ef⟩ := makeGraph (A := el w) (B := fun _ => True) H ⟨w,fun _ => Iff.rfl⟩
    (ProbeReal w L P B N i I S z u v t D)
    (ex (both (pairF 1 2 0) (probeRealF 3 4 5 6 7 8 9 10 11 12 13 14 15 2 0)))
    (push w (push L (push P (push B (push N (push i (push I (push S (push z (push u
      (push v (push t fun _ => D))))))))))))
    (by intros; simp only [exS,andS,pairS,probeRealS,push])
    (fun _ _ _ _ => trivial) (fun k _ => probeRealExists H w L P B N i I S z u v t D k)
  exact ⟨f,fun g => ⟨fun h => graphValUnique H h.1 gf fun k x => (h.2 k x).trans (ef k x).symm,
    fun e => e.symm ▸ (show ProbeRoster w L P B N i I S z u v t D f from ⟨gf,ef⟩)⟩⟩

end IU4102.Native
