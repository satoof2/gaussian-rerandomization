"""Calibrate the six-dimensional example in Section 5.2 without reading a dataset."""

from experiments.interior.solve import interior


def main():
    result = interior([0.1, 0.5, 2.4], [2, 2, 2], p=0.01, tau=0.18)
    boundary = result["boundary"]
    print(f"Minimum feasible cap     {boundary['m_p']:.9f}")
    print(f"Euclidean variance ratio {boundary['v_E']:.9f}")
    print(f"{'Rule':16} {'floor c':>13} {'threshold':>13} {'variance':>13} {'loss':>13}  status")

    def show(label, row, status):
        print(f"{label:16} {row['c']:13.10f} {row['t']:13.10f} "
              f"{row['V']:13.10f} {row['L']:13.10f}  {status}")

    show("Boundary", boundary, boundary["status"])
    if result["status"] != "certified":
        raise RuntimeError(result["reason"])
    candidate = result["trials"][-1]
    show("With slack", candidate, result["status"])
    print("Loss gap upper bound at the exact quantile:", candidate["gap_upper"])


if __name__ == "__main__":
    main()
