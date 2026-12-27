import IU11122CodeFamily

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}

variable {ρ m : V.obj}

def BitStream (V : ZFCModel.{0}) (k J l F D : V.obj) :=
  V.Map D J V.two ∧ (k = V.empty → ∀ a, V.mem a J → V.app D a = V.empty) ∧
    ∀ n m row, V.mem n V.omega → V.mem m V.omega → V.atPair l n row →
      V.app D (V.ordered n m) = V.app F (V.ordered row m)


variable {R : Forcing.Order V.toSets} (P : Presentation R) {G : Set V.obj}
    (gen : Generic R G)
local notation "𝓔" => extension P gen
local notation "ι" => check P gen

theorem check_two : ι V.two = (𝓔).two := by
  have e : ι V.two = (𝓔).succ (ι V.one) := old_succ P gen V.one
  rw [e,check_tag_one P gen]
  rfl

theorem check_lexicon (lx : Lexicon V J A L) : Lexicon 𝓔 (ι J) (ι A) (ι L) := by
  obtain ⟨⟨jp,⟨f,mf,inj⟩,book⟩,ml,onto⟩ := lx
  refine ⟨⟨check_product P gen jp,⟨ι f,check_map P gen mf,?_⟩,?_⟩,check_map P gen ml,?_⟩
  · intro x y hx hy eq
    obtain ⟨i,hi,rfl⟩ := (old_members P gen A _).mp hx
    obtain ⟨j,hj,rfl⟩ := (old_members P gen A _).mp hy
    rw [check_app P gen mf hi,check_app P gen mf hj] at eq
    exact congrArg ι (inj i j hi hj (check_injective P gen eq))
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := (old_members P gen A _).mp ha
    obtain ⟨m,w,t,rfl,mm,ne,⟨sub,n,mn,eq⟩,rows⟩ := book _ hi
    refine ⟨ι m,ι w,ι t,?_,(old_iff P gen _ _).mpr mm,
      fun e => ne (check_injective P gen e),⟨?_,ι n,(old_iff P gen _ _).mpr mn,
        check_equiv P gen eq⟩,?_⟩
    · rw [old_ordered P gen,old_ordered P gen]; rfl
    · intro a ha
      obtain ⟨k,hk,rfl⟩ := (old_members P gen w _).mp ha
      exact (old_iff P gen _ _).mpr (sub _ hk)
    · intro a ha
      obtain ⟨k,hk,rfl⟩ := (old_members P gen t _).mp ha
      obtain ⟨i,v,mi,mv,rfl⟩ := rows k hk
      have cv := check_map P gen mv
      rw [check_two P gen] at cv
      exact ⟨ι i,ι v,(old_iff P gen _ _).mpr mi,cv,old_ordered P gen _ _⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := (old_members P gen A _).mp ha
    obtain ⟨n,hn,eq⟩ := onto _ hi
    exact ⟨ι n,(old_iff P gen _ _).mpr hn,(check_app P gen ml hn).trans (congrArg ι eq)⟩

theorem check_digit (dt : Digit V L e n m w t) :
    Digit 𝓔 (ι L) (ι e) (ι n) (ι m) (ι w) (ι t) := by
  obtain ⟨a,ea,la⟩ := dt
  have em := (old_edge P gen _ _ _).mpr la
  rw [old_ordered P gen,old_ordered P gen] at em
  exact ⟨_,(old_edge P gen _ _ _).mpr ea,em⟩

theorem make_bits (jp : V.Product V.omega V.omega J) (cart : ProdSet V.toSets k V.omega j)
    (ro : Roster V k s l) {F : (𝓔).obj} (mf : (𝓔).Map F (ι j) (𝓔).two) :
    ∃ D, BitStream 𝓔 (ι k) (ι J) (ι l) F D := by
  let E := 𝓔
  have jp' := check_product P gen jp
  have cart' := check_product P gen cart
  obtain ⟨R,hR⟩ := E.relate (ι J) E.two (push (ι l) (push F (push (ι k) (E.env E.empty))))
    (fun z => ((z 4) = z 5 → z 1 = z 5) ∧
      ∀ n m row i, z 0 = E.ordered n m → E.atPair (z 2) n row →
        i = E.ordered row m → E.atPair (z 3) i (z 1)) (by int16410)
  obtain ⟨D,md,sel⟩ := select hR (by
    intro a ha
    obtain ⟨n,m,mn,mm,rfl⟩ := (jp' _).mp ha
    rcases ro with ⟨rfl,_,rfl⟩|ml
    · refine ⟨E.empty,(two_iff E.laws _).mpr (.inl rfl),fun _ => rfl,?_⟩
      intro n' m' row i _ e
      exact (E.laws.empty_spec _ e).elim
    have cm := check_map P gen ml
    have edge := cm.2 n mn
    have mi := (cart' _).mpr ⟨_,_,edge.1,mm,rfl⟩
    refine ⟨_,(mf.2 _ mi).1,fun eq => (nonempty_set (M := E) edge.1 eq).elim,?_⟩
    intro n' m' row i eq e ei
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := E) eq
    rw [ei,← map_at cm e]
    exact (mf.2 _ mi).2)
  refine ⟨D,md,fun eq a ma => (sel _ ma).1 eq,?_⟩
  intro n m row mn mm e
  exact (map_at mf ((sel _ ((jp' _).mpr ⟨n,m,mn,mm,rfl⟩)).2 n m row _ rfl e rfl)).symm

theorem bits_at (jp : V.Product V.omega V.omega J) (ofst : Offsets V k s J l ρ) {D F : (𝓔).obj}
    (bits : BitStream 𝓔 (ι k) (ι J) (ι l) F D) (hi : V.mem i s) (ea : V.atPair ρ i a) :
    (𝓔).app D (ι a) = (𝓔).app F (ι i) := by
  obtain ⟨a',ea',row,bit,n,rfl,rfl,er⟩ := ofst.2.2 _ hi
  have eq := (map_at ofst.2.1 ea).symm.trans (map_at ofst.2.1 ea')
  rw [eq,old_ordered P gen,old_ordered P gen]
  rcases ofst.1 with ⟨_,es,_⟩|ml
  · exact (V.laws.empty_spec _ (es ▸ hi)).elim
  apply bits.2.2 (ι n) (ι bit) (ι row) ((old_iff P gen _ _).mpr (pair_domain ml er).1) _ ((old_edge P gen _ _ _).mpr er)
  obtain ⟨n',b',_,mb,eq'⟩ := (jp _).mp (pair_domain ofst.2.1 ea').2
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq'
  exact (old_iff P gen _ _).mpr mb

end
end IU11122
