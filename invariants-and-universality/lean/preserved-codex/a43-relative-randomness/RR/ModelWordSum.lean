import RR.ModelWordStep
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩
local instance : Std.Associative (@times M) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (@times M) := ⟨times_comm⟩
variable {U W₁ : Real M → N M}

variable {b : N M} {g : Fn M}

theorem word_mono (u : Inside f) (v : Inside g)
    (t : ∀ w, Box n b w → f w ≤ g w) :
    totalWords b n f ≤ totalWords b n g := by
  apply (tokens_card b n u).subset (tokens_card b n v)
  rintro _ ⟨w,i,h,l,rfl⟩
  exact ⟨w,i,h,tll l (t _ h),rfl⟩

theorem word_eq (t : ∀ w, Box n b w → f w = g w) :
    totalWords b n f = totalWords b n g := by
  have z : tokens b n f = tokens b n g := by
    funext x
    apply propext
    constructor
    · rintro ⟨w,i,h,l,rfl⟩
      exact ⟨w,i,h,by rwa [←t _ h],rfl⟩
    rintro ⟨w,i,h,l,rfl⟩
    exact ⟨w,i,h,by rwa [t _ h],rfl⟩
  exact congrArg count z

theorem word_const (b n i : N M) :
    totalWords b n (fun _ => i) = times (volume b n) i := by
  obtain ⟨a,v⟩ := box_card b n
  exact (word_list (inside_const i) (fnVal M a) v).value

theorem word_add (b n : N M) (u : Inside f) (v : Inside g) :
    totalWords b n (fun w => plus (f w) (g w)) =
      plus (totalWords b n f) (totalWords b n g) := by
  obtain ⟨a,p⟩ := box_card b n
  let h := fnVal M a
  rw [totalWords,totalWords,totalWords,(word_list (inside_add u v) h p).value,
    (word_list u h p).value,(word_list v h p).value]
  let z := Num.norm (V.root M)
  exact sigma_add (graph_exists (t:=fun j => f (val M a j)) ((FnV.fixed u).call ((FnV.fixed h).call z)))
    (graph_exists (t:=fun j => g (val M a j)) ((FnV.fixed v).call ((FnV.fixed h).call z))) _

theorem word_times (b n i : N M) (u : Inside f) :
    totalWords b n (fun w => times i (f w)) =
      times i (totalWords b n f) := by
  obtain ⟨a,p⟩ := box_card b n
  let h := fnVal M a
  rw [totalWords,totalWords,(word_list (mult_in u i) h p).value,(word_list u h p).value]
  let z := Num.norm (V.root M)
  exact sigma_times i (graph_exists (t:=fun j => f (val M a j)) ((FnV.fixed u).call ((FnV.fixed h).call z))) _

theorem volume_pow (d n : N M) : volume (pow d) n = pow (times n d) := by
  apply D.ind (r:=fun i => volume (pow d) i = pow (times i d)) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (volumeD (Num.const _) i).eq (powD (timesD i (Num.const _)))
  · rw [volume,iter_zero _ (vol_step _),times0,pow,stretch_zero]
  intro j ih
  rw [volume,iter_succ _ (vol_step _),timesS,comm (times j d),←pow_mul,←ih]
  rfl

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
