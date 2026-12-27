import I8111Variable

/-! Uniform formulas for the fixed-level criterion, surjectivity and exact pushforward of the two strategy maps. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {R S₀ S₁ : Γ → Tree M}


def transfer (T _T₀ : Tree M) (G H : M.obj) (r : Prop) (n : N M) :=
  ∀ m : N M, m ≤ n → ∀ s, Legal T r m.v s → ∀ z, M.mem z (turns T r m.v) →
    read M G (snoc z (depth T z) (read M s z)) =
      snoc (read M G z) (depth T z) (read M (send H m s) (read M G z))

def inverseAt (T T₀ : Tree M) (G : M.obj) (n : N M) :=
  ∀ h, M.mem h T₀.nodes → depth T₀ h ≤ n →
    ∃ z, M.mem z T.nodes ∧ read M G z = h ∧
      ∀ y, M.mem y T.nodes → read M G y = h → y = z

def ValidAtLevel (T T₀ : Tree M) (n : N M) (x : M.obj) :=
  ValidCode T T₀ x ∧ inverseAt T T₀ (firstObj M x) n ∧
  transfer T T₀ (firstObj M x) (firstObj M (secondObj M x)) True n ∧
  transfer T T₀ (firstObj M x) (secondObj M (secondObj M x)) False n

theorem valid_level (T T₀ : Tree M) (n : N M) (x : M.obj) :
    ValidAtLevel T T₀ n x ↔ ∃ d : Cover T T₀, x = d.code ∧ Anchored d n := by
  rw [ValidAtLevel,valid_iff]
  constructor
  · rintro ⟨⟨d,rfl⟩,p,b,t⟩
    simp only [Cover.code,fst_pair,snd_pair] at p b t
    refine ⟨d,rfl,p,fun r => ?_⟩
    by_cases w : r
    · rw [propext (iff_true_intro w)]
      simpa only [transfer,Cover.table,chooseSide,ite_true] using b
    rw [propext (iff_false_intro w)]
    simpa only [transfer,Cover.table,chooseSide,ite_false] using t
  rintro ⟨d,rfl,p,b⟩
  have t := b True
  have f := b False
  simp only [Cover.table,chooseSide,ite_true,ite_false] at t f
  simp only [Cover.code,fst_pair,snd_pair]
  exact ⟨⟨d,rfl⟩,p,t,f⟩

theorem TV.inverseAtD (a : TV C R) (b : TV C S₀) (x : V C u) (l : Num C i) :
    D C (fun j => inverseAt (R j) (S₀ j) (u j) (i j)) := by
  let h := V.last C
  let z := V.last C.up
  let y := V.last C.up.up
  apply D.all
  apply D.imp (h.mem b.nodes.up)
  apply D.imp ((b.up.depth h).le l.up)
  apply D.ex
  apply D.and (z.mem a.nodes.up.up)
  apply D.and ((x.up.up.rd z).eq h.up)
  apply D.all
  exact (y.mem a.nodes.up.up.up).imp (((x.up.up.up.rd y).eq h.up.up).imp (y.eq z.up))

theorem TV.transferD (a : TV C R) (_b : TV C S₀) (x : V C u) (y : V C v) (r : Prop) (l : Num C i) :
    D C (fun j => transfer (R j) (S₀ j) (u j) (v j) r (i j)) := by
  let m := Num.norm (V.last C)
  let s := V.last C.up
  let z := V.last C.up.up
  let h := x.up.up.up.rd z
  let n := a.up.up.up.depth z
  apply D.allN
  apply D.imp (m.le l.up)
  apply D.all
  apply D.imp (a.up.up.legal r m.up.v s)
  apply D.all
  apply D.imp (z.mem (a.up.up.up.turns r m.up.up.v))
  exact (x.up.up.up.rd (snocD z n (s.up.rd z))).eq (snocD h n ((sendD y.up.up.up m.up.up s.up).rd h))

theorem TV.certified (a : TV C R) (b : TV C S₀) (x : V C u) (l : Num C i) :
    D C (fun j => ValidAtLevel (R j) (S₀ j) (i j) (u j)) :=
  let g := IU8111.fstD x
  let t := IU8111.sndD x
  (a.valid b x).and ((a.inverseAtD b g l).and ((a.transferD b g (IU8111.fstD t) True l).and
    (a.transferD b g (IU8111.sndD t) False l)))

end IU8111DC.TreeGame.Challenge
