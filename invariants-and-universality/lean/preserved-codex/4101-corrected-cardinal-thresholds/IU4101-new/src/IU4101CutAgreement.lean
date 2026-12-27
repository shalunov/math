import IU4101EvaluationUp
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101.Charts
open IU4102 IU4102.Native IU4103 IU4103.Form
universe u
variable {V : Type u} [Membership V V]
universe v
variable {U : Type v} [Membership U U] {i : U → V}

theorem matchIff {X B x y n J K f g E : V}
    (fb : fam B (el X)) (xj : val B x J) (yk : val B y K)
    {a : V} (gj : fam J (el a)) (gk : fam K (el a)) (nf : val J n f) (ng : val K n g) :
    EvaluatedMatch B E n x y ↔ hit E n f g ∧ hit E n g f := by
  refine ⟨?_,fun q => ⟨_,_,_,_,xj,yk,nf,ng,q⟩⟩
  rintro ⟨J',K',f',g',l,r,t,u,q⟩
  have ej := unique fb l xj
  have ek := unique fb r yk
  subst J' K'
  have ef := unique gj t nf
  have eg := unique gk u ng
  subst f' g'
  exact q

theorem cutAbs (H : ZF V) (h : ZF U) (e : Initial i)
    {w a L W P C E Q A G K M X B R b : U} {C' E' Q' G' K' M' X' B' R' : V}
    (ha : ord a) (ha' : ord (i a)) (tw : tower w a L C E Q)
    (tw' : tower (i w) (i a) (i L) C' E' Q') (lad : ladder (i w) (i a) (i L))
    (l : Computed w a L W P C E A G K M X B R)
    (r : Computed (i w) (i a) (i L) (i W) (i P) C' E' (i A) G' K' M' X' B' R')
    (tags : TagTrace i G K M G' K' M') (ba : le b a)
    (x y : U) (hx : x ∈ X) (hy : y ∈ X) :
    meet R' (i b) (i x) (i y) ↔ meet R b x y := by
  have up (z : U) (hz : z ∈ X) := (r.raw _).mpr (dataUp e ((l.raw _).mp hz))
  have lift (z j : U) (v : val B z j) : val B' (i z) (i j) := by
    obtain ⟨hz,k⟩ := (l.eval _ _).mp v
    exact (r.eval _ _).mpr ⟨up _ hz,evaluationUp H h e ha ha' tw tw' lad l.layout tags
      ((l.raw _).mp hz) k⟩
  obtain ⟨J,xj⟩ := total l.family hx
  obtain ⟨K,yk⟩ := total l.family hy
  have p := ((l.eval _ _).mp xj).2
  have q := ((l.eval _ _).mp yk).2
  have p' := ((r.eval _ _).mp (lift _ _ xj)).2
  have q' := ((r.eval _ _).mp (lift _ _ yk)).2
  have test (n : U) (nb : n ∈ b) :
      EvaluatedMatch B' E' (i n) (i x) (i y) ↔ EvaluatedMatch B E n x y := by
    have na := subOfLe ha ba _ nb
    obtain ⟨f,nf⟩ := total p.1 na
    obtain ⟨g,ng⟩ := total q.1 na
    obtain ⟨_,_,hf,_⟩ := p.2 n f na nf
    obtain ⟨_,_,hg,_⟩ := q.2 n g na ng
    have cmp := (towerAbsolute H h e tw tw' lad ha' (.inl na)).2
    exact (matchIff r.family (lift _ _ xj) (lift _ _ yk) p'.1 q'.1 (e.valUp nf) (e.valUp ng)).trans
      ((and_congr (hitUpDown e cmp hf hg) (hitUpDown e cmp hg hf)).trans
        (matchIff l.family xj yk p.1 q.1 nf ng).symm)
  have ba' : le (i b) (i a) := ba.imp (e.mem _ _).mpr (congrArg i)
  refine (r.cuts _ _ _ ba' (up _ hx) (up _ hy)).trans (Iff.trans ?_ (l.cuts _ _ _ ba hx hy).symm)
  refine ⟨fun m n nb => (test n nb).mp (m _ ((e.mem _ _).mpr nb)),fun m n nb => ?_⟩
  obtain ⟨d,db,rfl⟩ := (e.down _ _).mp nb
  exact (test d db).mpr (m d db)
end IU4101.Charts
